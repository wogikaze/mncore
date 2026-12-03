//! L1BM and L2BM state and instruction semantics (SDM 3.6.7, 3.6.8).
//!
//! Layouts follow the pseudo code of the SDM. Addresses are in long words.
//!
//! On a reduced topology (see `topology`), an L1B or MAB that does not exist reads as zero when
//! it is a source and is skipped when it is a destination, and an L1BM/L2BM address beyond the
//! reduced capacity is `ExecError::Range`. Addresses first wrap at the chip's size.

use rayon::prelude::*;
use crate::blockop::{L1Op, L2Op, Rrn, RrnOp};
use crate::float::{self, HALF};
use crate::machine::{Bus, ExecError, PES};
use crate::rrn;
use crate::topology::{fits, Topology};
use crate::vsm::{Expr, Operand};

// The real chip; a reduced topology has fewer units.
pub const L1BS: usize = PES / 64;
pub const L2BS: usize = L1BS / 8;
pub const L1BM_LONGS: usize = 8 * 1024;
pub const L2BM_LONGS: usize = 32 * 1024;
/// DRAM address registers (SDM 3.6.1.3): one 1,024-entry register file per group.
pub const DAR_ENTRIES: usize = 1024;
/// DAR write buffers (SDM 3.6.7.10): 512 address words per group.
pub const DARBUF_ENTRIES: usize = 512;

/// Memories of the L2B/L1B levels and the DAR path.
///
/// `l1bm` and `lbi` are indexed by dense L1B index (L2B * L1Bs per L2B + L1B), `l2bm` by L2B
/// (`group * 2 + l2b`). Every memory keeps the chip's size; the topology bounds the addresses.
pub struct Blocks {
    pub l1bm: Vec<Vec<u64>>,
    pub l2bm: Vec<Vec<u64>>,
    /// L1BM turnaround register ($lbi) of each L1B and cycle: a 64-long-word MSB plane followed
    /// by a 64-long-word LSB plane.  One-long-word transfers touch only the MSB plane; two-long
    /// word transfers and reads that feed T use both (SDM 3.6.8.2). It starts at zero and keeps
    /// its value across words without a PE-to-L1BM transfer (measured with the official
    /// emulator: the assembler accepts other words, nop included, between the transfer and the
    /// turnaround read).
    pub lbi: Vec<[[u64; 128]; 4]>,
    /// DRAM address registers of the four groups (`$dar<addr>`, SDM 3.6.1.3).
    pub dar: Vec<[u32; DAR_ENTRIES]>,
    /// DAR write buffers of the four groups (`l2bmdars`, SDM 3.6.7.10).
    pub darbuf: Vec<[u32; DARBUF_ENTRIES]>,
    /// Next DAR entry written by `l2bmdarw` (`MEM.darw_addr`).
    pub darw_addr: usize,
    /// Next DAR buffer entry read by `l2bmdarw` (`MEM.darbuf_read_addr`).
    pub darbuf_read_addr: usize,
    /// L2B number of the first word of the current run of consecutive `l2bmdars` words, if the
    /// previous j word had one (see `l2_dar`).
    pub dars_run: Option<usize>,
    topo: Topology,
}

impl Default for Blocks {
    fn default() -> Self {
        Blocks::with_topology(Topology::FULL)
    }
}

impl Blocks {
    pub fn with_topology(topo: Topology) -> Blocks {
        Blocks {
            l1bm: vec![vec![0; L1BM_LONGS]; topo.l1bs()],
            l2bm: vec![vec![0; L2BM_LONGS]; topo.l2b],
            lbi: vec![[[0; 128]; 4]; topo.l1bs()],
            dar: vec![[0; DAR_ENTRIES]; crate::mv::GROUPS],
            darbuf: vec![[0; DARBUF_ENTRIES]; crate::mv::GROUPS],
            darw_addr: 0,
            darbuf_read_addr: 0,
            dars_run: None,
            topo,
        }
    }

    pub fn topology(&self) -> &Topology {
        &self.topo
    }

    /// Physical address of long word `a` of the L1BM of dense L1B `l1b`: wrapped at the chip's
    /// size, then checked against the capacity.
    pub(crate) fn l1_addr(&self, l1b: usize, a: usize) -> Result<usize, ExecError> {
        let p = a % L1BM_LONGS;
        if fits(p as u64, self.topo.l1bm as u64, L1BM_LONGS as u64) {
            return Ok(p);
        }
        Err(ExecError::Range(format!(
            "L1BM {} long word address {p} is outside the capacity of {} long words",
            self.topo.l1b_name(l1b),
            self.topo.l1bm
        )))
    }

    /// Physical address of long word `a` of the L2BM of L2B `l2b`, as `l1_addr`.
    pub(crate) fn l2_addr(&self, l2b: usize, a: usize) -> Result<usize, ExecError> {
        let p = a % L2BM_LONGS;
        if fits(p as u64, self.topo.l2bm as u64, L2BM_LONGS as u64) {
            return Ok(p);
        }
        Err(ExecError::Range(format!(
            "L2BM {} long word address {p} is outside the capacity of {} long words",
            Topology::l2b_name(l2b),
            self.topo.l2bm
        )))
    }
}

/// Pending writes of a step to L1BM, L2BM and the turnaround register.
#[derive(Default)]
pub struct BlockWrites {
    /// Per L1B (dense index, grown on demand): (L1B, long word address, value, cycle,
    /// expression index), in the order the writes were made.
    pub l1bm: Vec<Vec<(usize, usize, u64, u8, u16)>>,
    /// Expression index for the next L1BM writes.
    pub expr: u16,
    pub l2bm: Vec<(usize, usize, u64)>,
    /// New turnaround contents per L1B, when a PE-to-L1BM transfer happened.
    pub lbi: Option<Vec<[[u64; 128]; 4]>>,
    /// `l2bmdarw` in this step; it runs after the step's `l2bmdars` (`Blocks::l2`).
    pub darw: bool,
}

impl BlockWrites {
    /// Records a write to L1BM long word `a` of L1B `b`.
    pub fn push_l1(&mut self, w: (usize, usize, u64, u8, u16)) {
        if self.l1bm.len() <= w.0 {
            self.l1bm.resize_with(w.0 + 1, Vec::new);
        }
        self.l1bm[w.0].push(w);
    }

    /// Every L1BM write, L1B by L1B.
    pub fn l1bm_writes(&self) -> impl Iterator<Item = &(usize, usize, u64, u8, u16)> {
        self.l1bm.iter().flatten()
    }
}

/// The L1BM operand of an L1BM expression: access length (2 or 4 words) and address (None
/// for the turnaround register).
pub fn l1_operand(op: &Operand) -> Option<(u8, Option<u32>)> {
    match op {
        Operand::L1bm { wl, addr } => Some((*wl, *addr)),
        _ => None,
    }
}

fn hi_lo(v: u64) -> [u32; 2] {
    [(v >> 32) as u32, v as u32]
}

fn bus_of(msb: u64, lsb: u64) -> Bus {
    let a = hi_lo(msb);
    let b = hi_lo(lsb);
    [a[0], a[1], b[0], b[1]]
}

fn long(bus: &Bus, k: usize) -> u64 {
    ((bus[2 * k] as u64) << 32) | bus[2 * k + 1] as u64
}

impl Blocks {
    /// Reads L1BM long word `addr` of an L1B, or position `addr` of the turnaround register.
    fn l1_read(&self, l1b: usize, addr: Option<u32>, offset: usize, cycle: usize) -> Result<u64, ExecError> {
        match addr {
            Some(a) => Ok(self.l1bm[l1b][self.l1_addr(l1b, a as usize + offset)?]),
            None => Ok(self.lbi[l1b][cycle][offset % 128]),
        }
    }

    /// What `l1bmp $lb0` (one long word, `wl` 2) gives each PE of every L1B (dense index), per
    /// cycle: long word `c` in cycle `c`.
    pub(crate) fn lb0_pbcast(&self) -> Result<Vec<[Bus; 4]>, ExecError> {
        (0..self.l1bm.len())
            .map(|l1b| {
                let mut v = [[0; 4]; 4];
                for (c, b) in v.iter_mut().enumerate() {
                    *b = bus_of(self.l1_read(l1b, Some(0), c, c)?, 0);
                }
                Ok(v)
            })
            .collect()
    }

    /// Values an L1BM-to-PE transfer delivers to every PE in every cycle, and the L1BM long
    /// word address each PE's MSB long word came from (None for the turnaround register).
    ///
    /// Only PEs of the topology receive values, so nothing is read for MABs that do not exist.
    #[allow(clippy::type_complexity)]
    pub fn l1_to_pe(&self, op: L1Op, src: &Operand) -> Result<(Vec<[Bus; 4]>, Vec<[Option<u32>; 4]>), ExecError> {
        let (wl, addr) = l1_operand(src).ok_or_else(|| ExecError::Unsupported(format!("L1BM source {src:?}")))?;
        let two = wl == 4;
        let nmab = self.topo.mab;
        let mut out = vec![[[0u32; 4]; 4]; self.topo.pes()];
        let mut from = vec![[None; 4]; self.topo.pes()];
        let per_l1b = nmab * 4;
        let per_block: Vec<Result<(), ExecError>> = out
            .par_chunks_mut(per_l1b)
            .zip(from.par_chunks_mut(per_l1b))
            .enumerate()
            .map(|(l1b, (out, from))| -> Result<(), ExecError> {
            for c in 0..4 {
                // For the turnaround register the address is relative to this cycle's block.
                let base = |step: usize| if addr.is_some() { c * step } else { 0 };
                for mab in 0..nmab {
                    for pe in 0..4 {
                        // Offsets of the MSB and (if any) LSB long words read for this PE.
                        // The turnaround register has a MSB and an LSB plane per cycle, so an
                        // L1BM-to-PE transfer that writes T (always two long words) gets one
                        // long word from each plane.
                        let (om, ol): (usize, Option<usize>) = match op {
                            L1Op::Pbcast => {
                                let o = if addr.is_some() { c } else { 0 };
                                if addr.is_none() {
                                    (o, Some(o + 64))
                                } else {
                                    (o, two.then_some(o + 4))
                                }
                            }
                            L1Op::Mbcast => {
                                if addr.is_none() {
                                    (pe, Some(pe + 64))
                                } else if two {
                                    (base(8) + pe, Some(base(8) + 4 + pe))
                                } else {
                                    (base(4) + pe, None)
                                }
                            }
                            L1Op::M4bcast => {
                                let i = mab >> 2;
                                if addr.is_none() {
                                    let o = if two { i * 8 + pe } else { i * 4 + pe };
                                    (o, Some(o + 64))
                                } else if two {
                                    (base(32) + i * 8 + pe, Some(base(32) + i * 8 + 4 + pe))
                                } else {
                                    (base(16) + i * 4 + pe, None)
                                }
                            }
                            L1Op::Distrib { mabdiff } => {
                                // PE (mab, pe) receives what MAB (mab - mabdiff) would have.
                                let src_mab = (mab as i32 - mabdiff as i32).rem_euclid(16) as usize;
                                let o = base(64) + src_mab * 4 + pe;
                                (o, if addr.is_none() { Some(o + 64) } else { None })
                            }
                            other => return Err(ExecError::Unsupported(format!("{other:?} is not an L1BM-to-PE transfer"))),
                        };
                        let m = self.l1_read(l1b, addr, om, c)?;
                        let l = match ol {
                            Some(o) => self.l1_read(l1b, addr, o, c)?,
                            None => 0,
                        };
                        let idx = mab * 4 + pe;
                        out[idx][c] = bus_of(m, l);
                        from[idx][c] = addr.map(|a| ((a as usize + om) % L1BM_LONGS) as u32);
                    }
                }
            }
            Ok(())
            })
            .collect();
        per_block.into_iter().collect::<Result<(), _>>()?;
        Ok((out, from))
    }

    /// Computes a PE-to-L1BM transfer from the PE values `src[pe][cycle]` (dense PE index).
    /// `src_two` tells whether the PE operand is two long words, which decides the width of
    /// reductions whose result is rounded to half precision. A MAB that does not exist in the
    /// topology contributes zero.
    pub fn pe_to_l1(&self, op: L1Op, dst: &Operand, src: &[[Bus; 4]], ext: bool, src_two: bool, w: &mut BlockWrites) -> Result<(), ExecError> {
        let (wl, addr) = l1_operand(dst).ok_or_else(|| ExecError::Unsupported(format!("L1BM destination {dst:?}")))?;
        let two = wl == 4;
        let nmab = self.topo.mab;
        let expr = w.expr;
        // Per L1B: the new turnaround register and the L1BM writes.
        let per_block = |l1b: usize| -> Result<([[u64; 128]; 4], Vec<(usize, usize, u64, u8, u16)>), ExecError> {
            // Positions not written keep their old values (measured with the emulator).
            let mut lbi = self.lbi[l1b];
            let mut writes = Vec::new();
            let mut items: Vec<(usize, u64)> = Vec::with_capacity(128);
            let mut turn: Vec<(usize, u64)> = Vec::with_capacity(128);
            let src_of = |mab: usize, pe: usize, c: usize| -> Bus {
                if self.topo.mab_absent(mab) {
                    [0; 4]
                } else {
                    src[(l1b * nmab + mab) * 4 + pe][c]
                }
            };
            for c in 0..4 {
                // (offset within this cycle's block, value); also the turnaround layout.
                items.clear();
                turn.clear();
                match op {
                    L1Op::Mwrite { mab } => {
                        for pe in 0..4 {
                            let b = &src_of(mab as usize, pe, c);
                            let hi = long(b, 0);
                            items.push((pe, hi));
                            turn.push((pe, hi));
                            if two {
                                let lo = long(b, 1);
                                items.push((4 + pe, lo));
                                turn.push((64 + pe, lo));
                            }
                        }
                    }
                    L1Op::M4write { mab } => {
                        for mo in 0..4 {
                            for pe in 0..4 {
                                let b = &src_of(mo * 4 + mab as usize, pe, c);
                                if two {
                                    let hi = long(b, 0);
                                    let lo = long(b, 1);
                                    items.push((mo * 8 + pe, hi));
                                    items.push((mo * 8 + 4 + pe, lo));
                                    turn.push((mo * 8 + pe, hi));
                                    turn.push((64 + mo * 8 + pe, lo));
                                } else {
                                    let hi = long(b, 0);
                                    items.push((mo * 4 + pe, hi));
                                    turn.push((mo * 4 + pe, hi));
                                }
                            }
                        }
                    }
                    L1Op::Gather { mabdiff } => {
                        for mab in 0..16 {
                            for pe in 0..4 {
                                let v = long(&src_of(mab, pe, c), 0);
                                let dst_mab = (mab as i32 + mabdiff as i32).rem_euclid(16) as usize;
                                items.push((dst_mab * 4 + pe, v));
                                turn.push((mab * 4 + pe, v));
                            }
                        }
                    }
                    L1Op::Reduce { rrn, round } | L1Op::Reduce4 { rrn, round }
                        if round || ext || rrn.prec == 'h' && rrn.op == RrnOp::Fadd =>
                    {
                        // Reductions with precision extension and/or output rounding (including
                        // the half-precision float reductions, which are implemented that way).
                        let four = matches!(op, L1Op::Reduce4 { .. });
                        let rounded = round || (rrn.prec == 'h' && rrn.op == RrnOp::Fadd);
                        for group in 0..(if four { 4 } else { 1 }) {
                            let mabs: Vec<usize> = if four { (group * 4..group * 4 + 4).collect() } else { (0..16).collect() };
                            let mut res: Vec<Bus> = Vec::new();
                            for pe in 0..4 {
                                let vals: Vec<Bus> = mabs.iter().map(|&m| src_of(m, pe, c)).collect();
                                res.push(reduce_buses(rrn, round, ext, two || (rounded && src_two), &vals, !four)?);
                            }
                            // The layout follows the word length of the L1BM operand, like the
                            // reductions without e/r (measured with the emulator): with `$llb` PE p
                            // owns long words p and 4 + p of each 8, with `$lb` long word p of each 4.
                            for pe in 0..4 {
                                let o = if two { group * 8 + pe } else { group * 4 + pe };
                                if rounded {
                                    // PE p's 4 halves stay together in one long word (measured with
                                    // the emulator); the orders in SDM 3.6.8.4 and 3.6.8.5 describe
                                    // the reduction circuit and cancel out. With `$llb` the lower
                                    // long word is 0; the turnaround register's LSB plane is kept.
                                    let v = (0..4).fold(0u64, |acc, j| {
                                        let l = long(&res[pe], j / 2);
                                        (acc << 16) | ((l >> (32 - 32 * (j % 2) as u32)) & 0xffff)
                                    });
                                    items.push((o, v));
                                    if two {
                                        items.push((o + 4, 0));
                                    }
                                    turn.push((o, v));
                                } else {
                                    // Extended inputs give two long words per PE; `$lb` stores only
                                    // the upper one, the turnaround register keeps both planes.
                                    let hi = long(&res[pe], 0);
                                    let lo = long(&res[pe], 1);
                                    items.push((o, hi));
                                    if two {
                                        items.push((o + 4, lo));
                                    }
                                    turn.push((o, hi));
                                    turn.push((64 + o, lo));
                                }
                            }
                        }
                    }
                    L1Op::Reduce { rrn, round } | L1Op::Reduce4 { rrn, round } => {
                        let four = matches!(op, L1Op::Reduce4 { .. });
                        for group in 0..(if four { 4 } else { 1 }) {
                            for pe in 0..4 {
                                let mabs: Vec<usize> = if four { (group * 4..group * 4 + 4).collect() } else { (0..16).collect() };
                                let vals: Vec<Bus> = mabs.iter().map(|&m| src_of(m, pe, c)).collect();
                                let red = reduce_buses(rrn, round, ext, two, &vals, !four)?;
                                if two {
                                    let (o0, o1) = if four { (group * 8 + pe, group * 8 + 4 + pe) } else { (pe, 4 + pe) };
                                    let (h0, h1) = (long(&red, 0), long(&red, 1));
                                    items.push((o0, h0));
                                    items.push((o1, h1));
                                    turn.push((o0, h0));
                                    turn.push((64 + o0, h1));
                                } else {
                                    let o = if four { group * 4 + pe } else { pe };
                                    let hi = long(&red, 0);
                                    items.push((o, hi));
                                    turn.push((o, hi));
                                }
                            }
                        }
                    }
                    other => return Err(ExecError::Unsupported(format!("{other:?} is not a PE-to-L1BM transfer"))),
                }
                for &(o, v) in &turn {
                    lbi[c][o % 128] = v;
                }
                if let Some(a) = addr {
                    let step = match op {
                        L1Op::Gather { .. } => 64,
                        L1Op::M4write { .. } | L1Op::Reduce4 { .. } => if two { 32 } else { 16 },
                        _ => if two { 8 } else { 4 },
                    };
                    for &(o, v) in &items {
                        writes.push((l1b, self.l1_addr(l1b, a as usize + c * step + o)?, v, c as u8, expr));
                    }
                }
            }
            Ok((lbi, writes))
        };
        let blocks: Vec<_> = (0..self.l1bm.len()).into_par_iter().map(per_block).collect();
        let mut lbi = Vec::with_capacity(blocks.len());
        for block in blocks {
            let (turn, writes) = block?;
            lbi.push(turn);
            if !writes.is_empty() {
                if w.l1bm.len() < lbi.len() {
                    w.l1bm.resize_with(lbi.len(), Vec::new);
                }
                let bucket = &mut w.l1bm[lbi.len() - 1];
                if bucket.is_empty() {
                    *bucket = writes;
                } else {
                    bucket.extend(writes);
                }
            }
        }
        w.lbi = Some(lbi);
        Ok(())
    }

    /// Computes an L2BM expression. `l2bmdars` updates the DAR state immediately and
    /// `l2bmdarw` when `w` is applied, so that in one step `l2bmdars` runs first whatever the
    /// written order (measured with the emulator; see `l2-darw-dars-same-step`). Every other
    /// form appends writes to `w`.
    pub fn l2(&mut self, e: &Expr, op: L2Op, w: &mut BlockWrites) -> Result<(), ExecError> {
        match op {
            L2Op::Dars => return self.l2_dar(e, op),
            L2Op::Darw => {
                w.darw = true;
                return Ok(());
            }
            _ => {}
        }
        let addr = |o: &Operand| -> Result<usize, ExecError> {
            match o {
                // The assembler accepts the turnaround register `$lbi` here and encodes it as
                // L1BM address 0 (measured with the emulator; see `l2-lbi-operand`).
                Operand::L1bm { addr, .. } => Ok(addr.unwrap_or(0) as usize),
                Operand::L2bm { addr, .. } => Ok(*addr as usize),
                other => Err(ExecError::Unsupported(format!("L2BM operand {other:?}"))),
            }
        };
        let a0 = addr(e.srcs.first().ok_or_else(|| ExecError::Unsupported("missing operand".into()))?)?;
        let a1 = addr(e.dsts.first().ok_or_else(|| ExecError::Unsupported("missing operand".into()))?)?;
        let topo = self.topo;
        // L1Bs that do not exist receive nothing, and read as zero as a source.
        let present = |b: usize| !topo.l1b_absent(b);
        for l2 in 0..self.l2bm.len() {
            let l1 = |b: usize| l2 * topo.l1b + b;
            let read_l1 = |b: usize, a: usize| -> Result<u64, ExecError> {
                if present(b) {
                    Ok(self.l1bm[l1(b)][self.l1_addr(l1(b), a)?])
                } else {
                    Ok(0)
                }
            };
            let read_l2 = |a: usize| -> Result<u64, ExecError> { Ok(self.l2bm[l2][self.l2_addr(l2, a)?]) };
            for c in 0..4 {
                match op {
                    L2Op::Bcast { set } => {
                        for b in (0..8).filter(|&b| set.contains(b) && present(b)) {
                            for k in 0..16 {
                                let v = read_l2(a0 + c * 16 + k)?;
                                w.push_l1((l1(b), self.l1_addr(l1(b), a1 + c * 16 + k)?, v, c as u8, w.expr));
                            }
                        }
                    }
                    L2Op::Bcast2 { set } => {
                        for b in (0..8).filter(|&b| set.contains(b) && present(b)) {
                            for k in 0..16 {
                                let v = read_l2(a0 + c * 64 + 16 * (b / 2) + k)?;
                                w.push_l1((l1(b), self.l1_addr(l1(b), a1 + c * 16 + k)?, v, c as u8, w.expr));
                            }
                        }
                    }
                    L2Op::Distrib { set } => {
                        for b in (0..8).filter(|&b| set.contains(b) && present(b)) {
                            for k in 0..8 {
                                let v = read_l2(a0 + c * 64 + 8 * b + k)?;
                                w.push_l1((l1(b), self.l1_addr(l1(b), a1 + c * 8 + k)?, v, c as u8, w.expr));
                            }
                        }
                    }
                    L2Op::FromL1b { l1b } => {
                        for k in 0..16 {
                            let v = read_l1(l1b as usize, a0 + c * 16 + k)?;
                            w.l2bm.push((l2, self.l2_addr(l2, a1 + c * 16 + k)?, v));
                        }
                    }
                    L2Op::Gather => {
                        for b in 0..8 {
                            for k in 0..8 {
                                let v = read_l1(b, a0 + c * 8 + k)?;
                                w.l2bm.push((l2, self.l2_addr(l2, a1 + c * 64 + 8 * b + k)?, v));
                            }
                        }
                    }
                    L2Op::Reduce { rrn, set } => {
                        for k in 0..16 {
                            // L1Bs outside the set send the identity element; L1Bs inside the set
                            // that do not exist send zero.
                            let mut vals: Vec<u64> = Vec::with_capacity(8);
                            for b in 0..8 {
                                vals.push(if set.contains(b) { read_l1(b, a0 + c * 16 + k)? } else { unit_long(rrn) });
                            }
                            w.l2bm.push((l2, self.l2_addr(l2, a1 + c * 16 + k)?, reduce_longs(rrn, &vals)));
                        }
                    }
                    L2Op::Reduce2 { rrn } => {
                        for g in 0..4 {
                            for k in 0..16 {
                                let vals = [read_l1(2 * g, a0 + c * 16 + k)?, read_l1(2 * g + 1, a0 + c * 16 + k)?];
                                w.l2bm.push((l2, self.l2_addr(l2, a1 + c * 64 + 16 * g + k)?, reduce_longs(rrn, &vals)));
                            }
                        }
                    }
                    L2Op::Imcast { set } => {
                        for s in (0..8).filter(|&b| set.contains(b)) {
                            for d in (0..8).filter(|&d| d != s && d as u8 & set.immode == s as u8 & set.immode && present(d)) {
                                for k in 0..16 {
                                    let v = read_l1(s, a0 + c * 16 + k)?;
                                    w.push_l1((l1(d), self.l1_addr(l1(d), a1 + c * 16 + k)?, v, c as u8, w.expr));
                                }
                            }
                        }
                    }
                    L2Op::Dars | L2Op::Darw => unreachable!(),
                }
            }
        }
        Ok(())
    }

    /// `l2bmdars` (SDM 3.6.7.10; `l2bmdarw` is `l2_dar_write`).
    ///
    /// `l2bmdars` reads 64 long words per cycle from one L2B of every group and
    /// splits each into two 32-bit address words (MSB first) in the group's
    /// DAR buffer. It also sets the DAR write address from `$dar<addr>` and
    /// resets the DAR buffer read address. `l2bmdarw` then copies four address
    /// words per group from the buffer into DAR.
    ///
    /// In a run of consecutive j words with `l2bmdars` (m words do not end a run, every other
    /// j word does, nop included), only the first word sets the DAR write address, resets the
    /// DAR buffer read address and chooses the L2B; the later words only refill the DAR buffer
    /// from their L2BM address, still from the first word's L2B. Measured with the official
    /// emulator; SDM 3.6.7.10 does not describe it.
    fn l2_dar(&mut self, e: &Expr, op: L2Op) -> Result<(), ExecError> {
        match op {
            L2Op::Dars => {
                let (addr, l2b) = match e.srcs.first() {
                    Some(Operand::L2bm { addr, l2b: Some(l2b) }) => (*addr as usize, *l2b as usize),
                    other => {
                        return Err(ExecError::Unsupported(format!(
                            "l2bmdars source {other:?} (needs $lc<addr>@.<l2b>)"
                        )))
                    }
                };
                let dar = match e.dsts.first() {
                    Some(Operand::Dar { addr }) if (*addr as usize) < DAR_ENTRIES => *addr as usize,
                    other => {
                        return Err(ExecError::Unsupported(format!(
                            "l2bmdars destination {other:?} (needs $dar<addr> below {DAR_ENTRIES})"
                        )))
                    }
                };
                if l2b >= 2 {
                    return Err(ExecError::Unsupported(format!("l2bmdars L2B number {l2b}")));
                }
                let first = self.dars_run.is_none();
                let l2b = *self.dars_run.get_or_insert(l2b);
                for cycle in 0..4 {
                    // Only groups with an L2B have DAR; an L2B that does not exist reads as zero.
                    for group in (0..crate::mv::GROUPS).filter(|&g| !self.topo.group_absent(g)) {
                        let unit = group * 2 + l2b;
                        for i in 0..64 {
                            let long = if self.topo.l2b_absent(unit) {
                                0
                            } else {
                                self.l2bm[unit][self.l2_addr(unit, addr + cycle * 64 + i)?]
                            };
                            self.darbuf[group][cycle * 128 + 2 * i] = (long >> 32) as u32;
                            self.darbuf[group][cycle * 128 + 2 * i + 1] = long as u32;
                        }
                    }
                }
                if first {
                    self.darw_addr = dar;
                    self.darbuf_read_addr = 0;
                }
            }
            _ => unreachable!(),
        }
        Ok(())
    }

    /// `l2bmdarw` (SDM 3.6.7.10), applied with the step's block writes (`Blocks::l2`).
    fn l2_dar_write(&mut self) {
        for _ in 0..4 {
            for group in 0..crate::mv::GROUPS {
                self.dar[group][self.darw_addr] = self.darbuf[group][self.darbuf_read_addr];
            }
            self.darw_addr = (self.darw_addr + 1) % DAR_ENTRIES;
            self.darbuf_read_addr = (self.darbuf_read_addr + 1) % DARBUF_ENTRIES;
        }
    }

    pub fn apply(&mut self, w: BlockWrites) {
        self.l1bm.par_iter_mut().zip(w.l1bm.par_iter()).for_each(|(mem, writes)| {
            for &(_, a, v, _, _) in writes {
                mem[a] = v;
            }
        });
        for (b, a, v) in w.l2bm {
            self.l2bm[b][a] = v;
        }
        if w.darw {
            self.l2_dar_write();
        }
    }
}

/// The identity element replicated over a long word.
fn unit_long(rrn: Rrn) -> u64 {
    let bits = rrn.bits();
    let u = rrn::unit_value(rrn);
    (0..64 / bits).fold(0u64, |acc, i| acc | (u << (i * bits)))
}

/// Reduces long words lane by lane in one stage (L2BM reductions).
fn reduce_longs(rrn: Rrn, vals: &[u64]) -> u64 {
    let bits = rrn.bits();
    let m = if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 };
    let out_fmt = rrn::fmt_of(rrn.prec);
    let mut out = 0u64;
    for lane in 0..64 / bits {
        let sh = 64 - bits * (lane + 1);
        let lanes: Vec<u64> = vals.iter().map(|v| (v >> sh) & m).collect();
        out |= (rrn::reduce(rrn, &lanes, out_fmt) & m) << sh;
    }
    out
}

/// Reduces the PE buses of one L1BM reduction lane over MABs (16x1: two stages of four).
///
/// Half-precision float reductions are single-precision reductions with input extension and
/// output rounding (SDM 3.6.8.5: `l1bmrhfadd` is an alias of `l1bmrffaddr` with `e` inputs).
/// With extension, the 4 halves of each PE's MSB long word become 4 singles (two long words).
/// Returns the reduced two long words; with rounding, each single lane holds a half.
fn reduce_buses(rrn: Rrn, round: bool, ext: bool, two: bool, vals: &[Bus], sixteen: bool) -> Result<Bus, ExecError> {
    let half_alias = rrn.prec == 'h' && rrn.op == RrnOp::Fadd;
    let ext = ext || half_alias;
    let round = round || half_alias;
    let rrn = if half_alias { Rrn { prec: 'f', ..rrn } } else { rrn };
    let vals: Vec<Bus> = if ext { vals.iter().map(extend_halves).collect() } else { vals.to_vec() };
    let two = two || ext;
    let bits = rrn.bits();
    let m = if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 };
    let longs = if two { 2 } else { 1 };
    let in_fmt = rrn::fmt_of(rrn.prec);
    let out_fmt = if round { HALF } else { in_fmt };
    let mut out = [0u32; 4];
    for k in 0..longs {
        let mut res = 0u64;
        for lane in 0..64 / bits {
            let sh = 64 - bits * (lane + 1);
            let lanes: Vec<u64> = vals.iter().map(|b| (long(b, k) >> sh) & m).collect();
            let r = if sixteen {
                let arr: [u64; 16] = lanes.try_into().unwrap();
                // The first stage rounds to single precision even when the output is half.
                rrn::reduce16(rrn, &arr, in_fmt, out_fmt)
            } else {
                rrn::reduce(rrn, &lanes, out_fmt)
            };
            // max / min select a single; with `r` it is rounded like the ALU `r` input option
            // (official emulator; mncore-fpga WP31). fadd rounds inside the reduction.
            let r = if round && matches!(rrn.op, RrnOp::Max | RrnOp::Min) {
                float::round_single_to_half(r)
            } else {
                r
            };
            // Rounded results are halves; keep them in the lane's low bits for round_layout.
            res |= (r & m) << sh;
        }
        let hl = hi_lo(res);
        out[2 * k] = hl[0];
        out[2 * k + 1] = hl[1];
    }
    Ok(out)
}

/// Precision extension of an L1BM reduction input: the 4 halves of the MSB long word become
/// 4 singles in two long words, in the same order.
///
/// The extension moves the fields and does not normalize (official emulator; mncore-fpga WP31):
/// the mantissa is kept, exponent 0 stays 0 and 63 becomes 255, so a half infinity with a
/// mantissa stays one and `fmax` / `fmin` compare it as such.
fn extend_halves(b: &Bus) -> Bus {
    let msb = long(b, 0);
    let s: Vec<u64> = (0..4).map(|j| extend_half_bits((msb >> (48 - 16 * j)) & 0xffff)).collect();
    bus_of((s[0] << 32) | s[1], (s[2] << 32) | s[3])
}

/// Field-wise half to single extension of `extend_halves`.
fn extend_half_bits(h: u64) -> u64 {
    let sign = (h >> 15) & 1;
    let e = (h >> 9) & 0x3f;
    let m = h & 0x1ff;
    let e = match e {
        0 => 0,
        0x3f => 0xff,
        e => e + 96,
    };
    (sign << 31) | (e << 23) | (m << 14)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn apply_turnaround(b: &mut Blocks, mut w: BlockWrites) {
        b.lbi = w.lbi.take().expect("PE-to-L1BM transfer updates the turnaround register");
        b.apply(w);
    }

    /// A one-long-word transfer writes only the MSB plane of the turnaround register.  A later
    /// transfer to T (which is always two long words) still receives the LSB plane written by an
    /// earlier two-long-word transfer; this is what `l1bmd $lbi $t` relies on in challenge 15.
    #[test]
    fn turnaround_lsb_plane_survives_one_long_transfers() {
        let mut b = Blocks::default();
        let mut src = vec![[[0u32; 4]; 4]; PES];
        for pe in 0..4 {
            src[pe][0] = bus_of(0x1000 + pe as u64, 0x2000 + pe as u64);
        }
        let mut w = BlockWrites::default();
        b.pe_to_l1(
            L1Op::Mwrite { mab: 0 },
            &Operand::L1bm { wl: 4, addr: None },
            &src,
            false,
            false,
            &mut w,
        )
        .unwrap();
        apply_turnaround(&mut b, w);

        // The gather is one-long-word: it overwrites the MSB plane only.
        let mut src = vec![[[0u32; 4]; 4]; PES];
        for pe in 0..4 {
            src[pe][0] = bus_of(0x3000 + pe as u64, 0);
        }
        let mut w = BlockWrites::default();
        b.pe_to_l1(
            L1Op::Gather { mabdiff: 0 },
            &Operand::L1bm { wl: 2, addr: None },
            &src,
            false,
            false,
            &mut w,
        )
        .unwrap();
        apply_turnaround(&mut b, w);

        let (out, _) =
            b.l1_to_pe(L1Op::Distrib { mabdiff: 0 }, &Operand::L1bm { wl: 2, addr: None }).unwrap();
        // MAB 0 PE 0: gather value in the MSB plane, individual transfer in the LSB plane.
        assert_eq!(out[0][0], bus_of(0x3000, 0x2000));
        // MAB 1 PE 0 was never touched by the individual transfer, so its LSB plane stays zero.
        assert_eq!(out[4][0], bus_of(0, 0));
    }
}
