//! Runs a whole program: PE statements, debug statements, and the official step count.

use std::collections::HashMap;

use crate::machine::{check_pe_access, ExecError, Machine, MaskState, MemRead, MemWrite};
use crate::machine::{GRF_WORDS, LM_WORDS};
use crate::mv::{MvKind, DRAM_LONGS, GROUPS};
use crate::topology::{fits, Topology};
use crate::vsm::{DebugLoc, Line, MemKind};

/// Key of one dumped value: memory name as printed by the emulator (`LM0`, `GREG1`, `TREG`,
/// `OMR`, ...), PE path (`n0c0b0m0p0`), and address. The address is the word address for
/// LM/GRF, the long word index for T (2 * cycle + k, as read by `d get $llt`), and
/// `entry * 4 + cycle` for the mask register.
pub type DumpKey = (String, String, u32);

pub struct Sim {
    pub m: Machine,
    /// Official score so far: the number of `j` + `m` instruction words.
    pub words: u64,
    /// Values printed by `d get`, keyed like `emu::parse_dump`.
    pub dump: HashMap<DumpKey, u64>,
    /// PDM and DRAM.
    pub off: crate::mv::OffChip,
    /// The DT done flags of the MV instructions and whether a `wait` stopped the program.
    pub dt: DtDone,
}

/// The DT done flags: per tag, the completed MV instructions no `wait` has consumed yet. MV
/// instructions complete in program order as they are issued, so the flags only depend on the
/// program text; the GPU backend lowers `wait` with the same rules.
#[derive(Clone)]
pub struct DtDone {
    done: [u8; 256],
    /// Set by a `wait` with no completed MV instruction of its tag: the instruction stream
    /// stops there for good, so no later PE or MV instruction executes. Debug statements still
    /// run (`pe-wait-no-mv`, `pe-wait-tags`).
    pub halted: bool,
}

impl Default for DtDone {
    fn default() -> Self {
        DtDone { done: [0; 256], halted: false }
    }
}

impl DtDone {
    /// Records the completion of an MV instruction (nothing for an untagged one).
    pub fn complete(&mut self, tag: Option<u8>) {
        if let Some(t) = tag {
            self.done[t as usize] = self.done[t as usize].saturating_add(1);
        }
    }

    /// `wait <tag>` (SDM 3.6.13), before the word it is issued with. As in the official
    /// emulator, it consumes the one completed MV instruction of its tag (tags are separate),
    /// stops the program when there is none, and is an error with two or more. After the
    /// program stopped, no wait is looked at (measured against the official emulator,
    /// `pe-wait-no-mv`, `pe-wait-double-done`, `pe-wait-tags`).
    pub fn wait(&mut self, tag: u8) -> Result<(), String> {
        if self.halted {
            return Ok(());
        }
        match self.done[tag as usize] {
            0 => self.halted = true,
            1 => self.done[tag as usize] = 0,
            _ => return Err("PE waits for double asserted DT done flag".into()),
        }
        Ok(())
    }

    /// Applies the `wait` of a PE word or nop line, if any; then whether the line executes.
    pub fn line(&mut self, line: &Line) -> Result<bool, String> {
        let wait = match line {
            Line::Pe(exprs) => exprs.iter().find_map(|e| match e.op {
                crate::vsm::Op::Wait(t) => Some(t),
                _ => None,
            }),
            Line::Nop { wait, .. } => *wait,
            _ => None,
        };
        if let Some(t) = wait {
            self.wait(t)?;
        }
        Ok(!self.halted)
    }
}

#[derive(Debug)]
pub struct RunError {
    pub line: usize,
    /// Index of the failing statement's first instruction word in the program (the `j`/`m`
    /// words before it). With `ExecError::Range` this is the word number an E_RANGE trap
    /// reports.
    pub word: u64,
    pub msg: String,
}

impl RunError {
    /// Whether the run stopped at an access beyond a reduced capacity (`ExecError::Range`).
    pub fn is_range(&self) -> bool {
        self.msg.starts_with("E_RANGE: ")
    }
}

impl Default for Sim {
    fn default() -> Self {
        Self::new()
    }
}

impl Sim {
    /// The full chip.
    pub fn new() -> Sim {
        Sim::with_topology(Topology::FULL)
    }

    /// A chip with the units and capacities of `topo` (see `topology`).
    pub fn with_topology(topo: Topology) -> Sim {
        Sim {
            m: Machine::with_topology(topo),
            words: 0,
            dump: HashMap::new(),
            off: Default::default(),
            dt: DtDone::default(),
        }
    }

    pub fn topology(&self) -> &Topology {
        self.m.topology()
    }

    pub fn run(&mut self, lines: &[(usize, Line)]) -> Result<(), RunError> {
        let mut result = Ok(());
        for (lineno, line) in lines {
            let word = self.words;
            if let Err(e) = self.exec_deferred(line) {
                result = Err(RunError { line: *lineno, word, msg: e.message() });
                break;
            }
        }
        self.m.sync();
        result
    }

    /// Executes one line. The machine state is complete afterwards (see `Machine::sync`).
    pub fn exec(&mut self, line: &Line) -> Result<(), ExecError> {
        let result = self.exec_deferred(line);
        self.m.sync();
        result
    }

    /// Executes one line, leaving implicit forwarding-register updates deferred: call
    /// `self.m.sync()` before reading `$mreadf` or `$lbf` of the PEs directly.
    pub fn exec_deferred(&mut self, line: &Line) -> Result<(), ExecError> {
        self.words += line.words() as u64;
        if let Line::Pe(exprs) = line {
            crate::issue::check(exprs).map_err(ExecError::Assembly)?;
        }
        // After a `wait` stopped the program, only debug statements and directives run.
        if matches!(line, Line::Pe(_) | Line::Nop { .. } | Line::Mv(_))
            && !self.dt.line(line).map_err(ExecError::Runtime)?
        {
            return Ok(());
        }
        match line {
            Line::Pe(exprs) => self.m.step(exprs)?,
            // A nop word ends a run of consecutive `l2bmdars` words (`Blocks::l2_dar`).
            Line::Nop { .. } => self.m.blocks.dars_run = None,
            Line::MaskDirective { wl, targets, entry } => {
                self.m.mask_state = MaskState { wl: *wl, targets: *targets, entry: *entry };
            }
            Line::DebugSet { loc, count, payload } => {
                self.m.sync();
                self.debug_set(loc, *count, payload)?
            }
            Line::DebugGet { loc, count, .. } => {
                self.m.sync();
                self.debug_get(loc, *count)?
            }
            Line::DramSet { group, addr, payload } => {
                // The DRAM of a group without L2Bs does not exist.
                if self.topology().group_absent(*group as usize) {
                    return Ok(());
                }
                let dram = self.topology().dram;
                for (i, v) in payload.iter().enumerate() {
                    let a = addr + i as u64;
                    if !fits(a, dram, DRAM_LONGS) {
                        return Err(off_range("DRAM", *group as usize, a, dram));
                    }
                    self.off.dram[*group as usize].set(a, *v);
                }
            }
            Line::Mv(mv) if mv.kind != MvKind::Nop && mv.size == 0 => {
                // The assembler accepts `/n0`; the emulator stops when it runs the instruction.
                return Err(ExecError::Runtime(format!("`{}`: nw should be larger than 0", mv.text)));
            }
            Line::Mv(mv) => {
                self.off.exec(&mut self.m.blocks, mv)?;
                self.dt.complete(mv.tag);
            }
        }
        Ok(())
    }

    /// Dense indices of the PEs of the topology that a debug location selects.
    fn pes_of(topo: &Topology, loc: &DebugLoc) -> Vec<usize> {
        (0..topo.pes())
            .filter(|&i| {
                let id = topo.pe_id(i);
                loc.group.is_none_or(|g| g == id.group)
                    && loc.l2b.is_none_or(|g| g == id.l2b)
                    && loc.l1b.is_none_or(|g| g == id.l1b)
                    && loc.mab.is_none_or(|g| g == id.mab)
                    && loc.pe.is_none_or(|g| g == id.pe)
            })
            .collect()
    }

    /// Indices of the L1Bs (dense) or L2Bs of the topology that a debug location selects.
    fn blocks_of(topo: &Topology, loc: &DebugLoc, l1: bool) -> Vec<usize> {
        let n = if l1 { topo.l1bs() } else { topo.l2b };
        (0..n)
            .filter(|&i| {
                let (g, c, b) = if l1 { topo.l1b_coords(i) } else { (i / 2, i % 2, 0) };
                loc.group.is_none_or(|x| x as usize == g)
                    && loc.l2b.is_none_or(|x| x as usize == c)
                    && (!l1 || loc.l1b.is_none_or(|x| x as usize == b))
            })
            .collect()
    }

    /// Physical address of long word `a` of an L1BM (dense L1B index) or L2BM.
    fn block_addr(&self, l1: bool, unit: usize, a: usize) -> Result<usize, ExecError> {
        if l1 {
            self.m.blocks.l1_addr(unit, a)
        } else {
            self.m.blocks.l2_addr(unit, a)
        }
    }

    fn debug_set(&mut self, loc: &DebugLoc, count: u32, payload: &[u64]) -> Result<(), ExecError> {
        let topo = *self.topology();
        if matches!(loc.mem, MemKind::L1bm | MemKind::L2bm) {
            if loc.wl != 2 {
                return Err(ExecError::Unsupported("d set of L1BM/L2BM with two long word access".into()));
            }
            let l1 = loc.mem == MemKind::L1bm;
            for b in Self::blocks_of(&topo, loc, l1) {
                for i in 0..count as usize {
                    let a = self.block_addr(l1, b, loc.addr as usize + i)?;
                    let mem = if l1 { &mut self.m.blocks.l1bm[b] } else { &mut self.m.blocks.l2bm[b] };
                    mem[a] = payload[i];
                }
            }
            return Ok(());
        }
        // Payload long words per access unit: word access writes the MSB word of each long word.
        for pe in Self::pes_of(&topo, loc) {
            let p = &mut self.m.pes[pe];
            match loc.mem {
                MemKind::T => {
                    // `$lt`/`$t` sets the MSB long word of cycle i; `$llt` sets both long words.
                    // Unlike `d get`, more than four cycles is an error.
                    if count > 4 {
                        return Err(ExecError::Runtime(format!("d set of {count} T register cycles (at most 4)")));
                    }
                    let per = if loc.wl == 4 { 2 } else { 1 };
                    for i in 0..count as usize {
                        for k in 0..per {
                            let v = payload[i * per + k];
                            let w = (i % 4) * 4 + 2 * k;
                            p.t[w] = (v >> 32) as u32;
                            p.t[w + 1] = v as u32;
                        }
                    }
                }
                MemKind::Lm0 | MemKind::Lm1 | MemKind::Grf0 | MemKind::Grf1 => {
                    if let Some(t) = self.m.tracer.borrow_mut().as_mut() {
                        let name = match loc.mem {
                            MemKind::Lm0 => "lm0",
                            MemKind::Lm1 => "lm1",
                            MemKind::Grf0 => "grf0",
                            _ => "grf1",
                        };
                        let words: Vec<u32> = match loc.wl {
                            1 => payload.iter().take(count as usize).map(|v| (v >> 32) as u32).collect(),
                            _ => payload.iter().take(count as usize).flat_map(|v| [(v >> 32) as u32, *v as u32]).collect(),
                        };
                        let addr = if loc.wl == 1 { loc.addr } else { loc.addr & !1 };
                        t.pe(pe, 0, name, true, Some(addr), &words);
                    }
                    // The emulator aborts on a word address past the end instead of wrapping.
                    let full = pe_mem_words(loc.mem);
                    let check = |a: usize| -> Result<(), ExecError> {
                        if a >= full {
                            return Err(ExecError::Runtime(format!(
                                "d set {:?} word address {a} is out of range ({full} words)",
                                loc.mem
                            )));
                        }
                        check_pe_access(&topo, loc.mem, pe, a, 1)
                    };
                    match loc.wl {
                        1 => {
                            for i in 0..count as usize {
                                let a = loc.addr as usize + i;
                                check(a)?;
                                self.m.mem.poke(loc.mem, pe, a, (payload[i] >> 32) as u32);
                            }
                        }
                        2 => {
                            // A long word access rounds an odd word address down to even.
                            let base = loc.addr as usize & !1;
                            for i in 0..count as usize {
                                let a = base + 2 * i;
                                check(a)?;
                                self.m.mem.poke(loc.mem, pe, a, (payload[i] >> 32) as u32);
                                check(a + 1)?;
                                self.m.mem.poke(loc.mem, pe, a + 1, payload[i] as u32);
                            }
                        }
                        _ => return Err(ExecError::Unsupported("d set with two long word access".into())),
                    }
                }
                other => return Err(ExecError::Unsupported(format!("d set to {other:?}"))),
            }
        }
        Ok(())
    }

    fn debug_get(&mut self, loc: &DebugLoc, count: u32) -> Result<(), ExecError> {
        let topo = *self.topology();
        if matches!(loc.mem, MemKind::Dram | MemKind::Pdm) {
            // Named like the emulator. Like the emulator, `d get $p` prints DRAM at the same
            // address under the name PIU, not PDM (mncore-fpga docs/divergences.md entry 26;
            // tests/debug_reference.rs). PDM itself works: MV instructions read what was written.
            let name = if loc.mem == MemKind::Dram { "DRAM" } else { "PIU" };
            for g in (0..GROUPS).filter(|&g| !topo.group_absent(g) && loc.group.is_none_or(|x| x as usize == g)) {
                for i in 0..count as u64 {
                    let a = loc.addr as u64 + i;
                    if !fits(a, topo.dram, DRAM_LONGS) {
                        return Err(off_range("DRAM", g, a, topo.dram));
                    }
                    let v = self.off.dram[g].get(a);
                    self.dump.insert((name.into(), format!("n{g}"), a as u32), v);
                }
            }
            return Ok(());
        }
        if matches!(loc.mem, MemKind::L1bm | MemKind::L2bm) {
            if loc.wl != 2 {
                return Err(ExecError::Unsupported("d get of L1BM/L2BM with two long word access".into()));
            }
            let l1 = loc.mem == MemKind::L1bm;
            for b in Self::blocks_of(&topo, loc, l1) {
                let name = if l1 { "L1BM" } else { "L2BM" };
                let path = if l1 { topo.l1b_name(b) } else { Topology::l2b_name(b) };
                for i in 0..count as usize {
                    let a = self.block_addr(l1, b, loc.addr as usize + i)?;
                    let v = if l1 { self.m.blocks.l1bm[b][a] } else { self.m.blocks.l2bm[b][a] };
                    self.dump.insert((name.into(), path.clone(), a as u32), v);
                }
            }
            return Ok(());
        }
        let name = match loc.mem {
            MemKind::Lm0 => "LM0",
            MemKind::Lm1 => "LM1",
            MemKind::Grf0 => "GREG0",
            MemKind::Grf1 => "GREG1",
            MemKind::T => "TREG",
            MemKind::Omr => "OMR",
            other => return Err(ExecError::Unsupported(format!("d get of {other:?}"))),
        };
        for pe in Self::pes_of(&topo, loc) {
            let p = &self.m.pes[pe];
            let pname = topo.pe_id(pe).name();
            if loc.mem == MemKind::Omr {
                for i in 0..count {
                    let entry = loc.addr + i;
                    for c in 0..4u32 {
                        let v = match entry {
                            0 => 0xf,
                            1..=15 => (p.mask[entry as usize] >> (4 * c)) & 0xf,
                            _ => if (entry >> (3 - c)) & 1 == 1 { 0xf } else { 0 },
                        };
                        self.dump.insert((name.into(), pname.clone(), entry * 4 + c), v as u64);
                    }
                }
                continue;
            }
            if loc.mem == MemKind::T {
                // `$lt` reads the MSB long word of cycle i % 4; `$llt` reads both long words.
                let per = if loc.wl == 4 { 2 } else { 1 };
                for i in 0..count as usize {
                    for k in 0..per {
                        let w = (i % 4) * 4 + 2 * k;
                        let v = ((p.t[w] as u64) << 32) | p.t[w + 1] as u64;
                        let key = if per == 2 { (i * 2 + k) as u32 } else { i as u32 };
                        self.dump.insert((name.into(), pname.clone(), key), v);
                    }
                }
                continue;
            }
            if loc.wl != 2 {
                return Err(ExecError::Unsupported("d get with word or two long word access".into()));
            }
            // The value comes from the address rounded down to even, but the dump is labeled
            // with the address as written.
            let base = loc.addr as usize & !1;
            for i in 0..count as usize {
                let (mem, a) = past_end(loc.mem, base + 2 * i);
                let v = match mem {
                    Some(mem) => {
                        check_pe_access(&topo, mem, pe, a, 2)?;
                        ((self.m.mem.peek(mem, pe, a) as u64) << 32) | self.m.mem.peek(mem, pe, a + 1) as u64
                    }
                    None => 0,
                };
                self.dump.insert((name.into(), pname.clone(), loc.addr + 2 * i as u32), v);
            }
        }
        Ok(())
    }
}

/// Size in words of LM0/LM1 or GRF0/GRF1 on the full chip.
fn pe_mem_words(mem: MemKind) -> usize {
    match mem {
        MemKind::Lm0 | MemKind::Lm1 => LM_WORDS,
        _ => GRF_WORDS,
    }
}

/// Where `d get` of a PE memory reads word address `a`. The emulator does not check the
/// address: past the end of a memory it reads on into the next one of the same PE in the order
/// LM0, LM1, GRF0, GRF1, and past GRF1 it prints 0 (`None`).
fn past_end(mem: MemKind, mut a: usize) -> (Option<MemKind>, usize) {
    const CHAIN: [MemKind; 4] = [MemKind::Lm0, MemKind::Lm1, MemKind::Grf0, MemKind::Grf1];
    let start = CHAIN.iter().position(|&m| m == mem).expect("PE word memory");
    for &m in &CHAIN[start..] {
        if a < pe_mem_words(m) {
            return (Some(m), a);
        }
        a -= pe_mem_words(m);
    }
    (None, 0)
}

/// E_RANGE of a PDM or DRAM address in a debug or DRAM initialization statement.
fn off_range(name: &str, group: usize, a: u64, cap: u64) -> ExecError {
    ExecError::Range(format!("{name} n{group} long word address {a} is outside the capacity of {cap} long words"))
}

