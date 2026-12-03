//! Minimal CUDA Driver API and NVRTC wrapper for the GPU backend.
//!
//! The libraries are loaded at runtime so the CPU build does not need a CUDA
//! toolchain. On WSL the driver comes from `/usr/lib/wsl/lib/libcuda.so.1`;
//! NVRTC comes from the PyTorch CUDA wheels unless `NVRTC_LIB` is set.

use std::cell::Cell;
use std::ffi::{c_char, c_int, c_void, CStr, CString};
use std::path::Path;

use libloading::Library;

mod jit;
mod program;
pub use jit::{JitProgram, Timeline, TimelineOp};
pub use program::{
    check_wait, implied_mread_op, interleave_l1bm_writes, lower_program, order_word, GpuOp, GpuProgram, LoweredProgram, PROGRAM_BLOCKS, PROGRAM_FLAG_BARRIER,
    PROGRAM_KIND_NAMES, PROGRAM_THREADS,
};

use crate::blockop::{L1Op, L2Op, Rrn, RrnOp};
use crate::float::{DOUBLE, HALF, SINGLE};
use crate::machine::MaskState;
use crate::mv::{Mv, MvKind, MvOperand};
use crate::vsm::{Expr, FixedKind, FwdKind, MauKind, MaskSel, MaskSource, MemKind, Op, Operand, Prec};

type CuResult = c_int;
type CuDevice = c_int;
type CuContext = *mut c_void;
type CuStream = *mut c_void;
type CuStreamCreate = unsafe extern "C" fn(*mut CuStream, u32) -> CuResult;
type CuStreamDestroy = unsafe extern "C" fn(CuStream) -> CuResult;
type CuGraph = *mut c_void;
type CuGraphExec = *mut c_void;
type CuStreamBeginCapture = unsafe extern "C" fn(CuStream, u32) -> CuResult;
type CuStreamEndCapture = unsafe extern "C" fn(CuStream, *mut CuGraph) -> CuResult;
type CuGraphInstantiateWithFlags = unsafe extern "C" fn(*mut CuGraphExec, CuGraph, u64) -> CuResult;
type CuGraphLaunch = unsafe extern "C" fn(CuGraphExec, CuStream) -> CuResult;
type CuGraphExecDestroy = unsafe extern "C" fn(CuGraphExec) -> CuResult;
type CuGraphDestroy = unsafe extern "C" fn(CuGraph) -> CuResult;
type CuEvent = *mut c_void;
type CuEventCreate = unsafe extern "C" fn(*mut CuEvent, u32) -> CuResult;
type CuEventRecord = unsafe extern "C" fn(CuEvent, CuStream) -> CuResult;
type CuEventRecordWithFlags = unsafe extern "C" fn(CuEvent, CuStream, u32) -> CuResult;
type CuEventSynchronize = unsafe extern "C" fn(CuEvent) -> CuResult;
type CuEventElapsedTime = unsafe extern "C" fn(*mut f32, CuEvent, CuEvent) -> CuResult;
type CuModule = *mut c_void;
type CuFunction = *mut c_void;
type CuDevicePtr = u64;

/// Matrix-register words: 1,024 MABs x 2 faces x 16 physical rows x 8 words.
pub const MAT_WORDS: usize = (crate::machine::PES / 4) * 2 * 16 * 8;

type CuInit = unsafe extern "C" fn(u32) -> CuResult;
type CuDeviceGet = unsafe extern "C" fn(*mut CuDevice, c_int) -> CuResult;
type CuDeviceGetAttribute = unsafe extern "C" fn(*mut c_int, c_int, CuDevice) -> CuResult;
type CuCtxCreate = unsafe extern "C" fn(*mut CuContext, u32, CuDevice) -> CuResult;
type CuCtxDestroy = unsafe extern "C" fn(CuContext) -> CuResult;
type CuCtxSync = unsafe extern "C" fn() -> CuResult;
type CuModuleLoad = unsafe extern "C" fn(*mut CuModule, *const c_void, u32, *const c_void, *const c_void) -> CuResult;
type CuModuleGetFunction = unsafe extern "C" fn(*mut CuFunction, CuModule, *const c_char) -> CuResult;
type CuMemAlloc = unsafe extern "C" fn(*mut CuDevicePtr, usize) -> CuResult;
type CuMemFree = unsafe extern "C" fn(CuDevicePtr) -> CuResult;
type CuMemcpyHtoD = unsafe extern "C" fn(CuDevicePtr, *const c_void, usize) -> CuResult;
type CuMemcpyDtoD = unsafe extern "C" fn(*mut c_void, *const c_void, usize) -> CuResult;
type CuMemcpyDtoDAsync = unsafe extern "C" fn(*mut c_void, *const c_void, usize, CuStream) -> CuResult;
type CuMemcpyDtoH = unsafe extern "C" fn(*mut c_void, CuDevicePtr, usize) -> CuResult;
type CuLaunchKernel = unsafe extern "C" fn(
    CuFunction,
    u32,
    u32,
    u32,
    u32,
    u32,
    u32,
    u32,
    *mut c_void,
    *mut *mut c_void,
    *mut *mut c_void,
) -> CuResult;
type CuLaunchCooperativeKernel = unsafe extern "C" fn(
    CuFunction,
    u32,
    u32,
    u32,
    u32,
    u32,
    u32,
    u32,
    *mut c_void,
    *mut *mut c_void,
) -> CuResult;
type CuModuleGetGlobal =
    unsafe extern "C" fn(*mut CuDevicePtr, *mut usize, CuModule, *const c_char) -> CuResult;
type CuFuncGetAttribute = unsafe extern "C" fn(*mut c_int, c_int, CuFunction) -> CuResult;
type CuGetErrorString = unsafe extern "C" fn(CuResult, *mut *const c_char) -> CuResult;

type NvrtcResult = c_int;
type NvrtcProgram = *mut c_void;
type NvrtcCreate = unsafe extern "C" fn(
    *mut NvrtcProgram,
    *const c_char,
    *const c_char,
    c_int,
    *const *const c_char,
    *const *const c_char,
) -> NvrtcResult;
type NvrtcCompile = unsafe extern "C" fn(NvrtcProgram, c_int, *const *const c_char) -> NvrtcResult;
type NvrtcGetSize = unsafe extern "C" fn(NvrtcProgram, *mut usize) -> NvrtcResult;
type NvrtcGet = unsafe extern "C" fn(NvrtcProgram, *mut c_char) -> NvrtcResult;
type NvrtcDestroy = unsafe extern "C" fn(*mut NvrtcProgram) -> NvrtcResult;

macro_rules! load {
    ($lib:expr, $name:literal, $ty:ty) => {{
        let symbol: libloading::Symbol<'_, $ty> = unsafe { $lib.get($name) }
            .map_err(|e| format!("{}: {e}", String::from_utf8_lossy(&$name[..$name.len() - 1])))?;
        *symbol
    }};
}

fn mem_source(op: &Operand, allow_neg: bool, allow_mask: bool) -> Option<MauSrc> {
    let Operand::Mem {
        mem,
        wl,
        addr,
        neg,
        ext,
        rnd,
        mask,
    } = op
    else {
        return None;
    };
    if (*wl != 1 && *wl != 2 && *wl != 4)
        || (!allow_neg && *neg)
        || *ext
        || *rnd
        || (!allow_mask && mask.is_some())
    {
        return None;
    }
    let mem = match mem {
        MemKind::Lm0 => 0,
        MemKind::Lm1 => 1,
        MemKind::Grf0 => 2,
        MemKind::Grf1 => 3,
        MemKind::T => {
            return Some(MauSrc {
                mem: 6,
                wl: 4,
                base: [0; 4],
                neg: *neg,
                ..MauSrc::default()
            })
        }
        _ => return None,
    };
    Some(MauSrc {
        mem,
        wl: *wl,
        base: addr.cycles,
        neg: *neg,
        t_indirect: addr.t_indirect,
        madpe: addr.madpe.unwrap_or(MADPE_NONE),
    })
}

/// Resolves the single-line or directive write mask of one L1BM-to-PE destination.
fn resolve_mask(op: &Operand, state: MaskState, single_line: bool) -> MaskInfo {
    let none = MaskInfo {
        kind: 0,
        entry: 0,
        pattern: 0,
        ll: false,
    };
    let (mem, explicit) = match op {
        Operand::Mem { mem, mask, .. } => (*mem, *mask),
        Operand::Bar { lm1, mask, .. } => {
            (if *lm1 { MemKind::Lm1 } else { MemKind::Lm0 }, *mask)
        }
        _ => return none,
    };
    let directive = if single_line {
        None
    } else {
        let t = state.targets;
        let on = match mem {
            MemKind::Grf0 => t.grf0,
            MemKind::Grf1 => t.grf1,
            MemKind::T => t.t,
            MemKind::Lm0 => t.lm0,
            MemKind::Lm1 => t.lm1,
            _ => false,
        };
        if on && state.entry != 0 {
            Some(MaskSel {
                ll: state.wl == 4,
                source: MaskSource::Entry(state.entry),
            })
        } else {
            None
        }
    };
    let Some(sel) = explicit.or(directive) else {
        return none;
    };
    match sel.source {
        MaskSource::Entry(entry) => MaskInfo {
            kind: 1,
            entry,
            pattern: 0,
            ll: sel.ll,
        },
        MaskSource::Pattern(p) => MaskInfo {
            kind: 2,
            entry: 0,
            pattern: p.iter().enumerate().fold(0u8, |acc, (i, &on)| {
                acc | ((on as u8) << i)
            }),
            ll: sel.ll,
        },
    }
}

/// One source or destination of a MAU line: memory kind (0 LM0, 1 LM1,
/// 2 GRF0, 3 GRF1) and the already-aligned base word address per cycle.
#[derive(Clone, Copy, Debug)]
pub struct MauSrc {
    pub mem: u8,
    pub wl: u8,
    pub base: [u32; 4],
    pub neg: bool,
    /// `t`: add the cycle's T register word to the address (LM0 in the SDM).
    pub t_indirect: bool,
    /// `j<madpe>`: PEs at or below this PE number add one access length.
    pub madpe: u8,
}

impl Default for MauSrc {
    fn default() -> Self {
        MauSrc {
            mem: 0,
            wl: 1,
            base: [0; 4],
            neg: false,
            t_indirect: false,
            madpe: MADPE_NONE,
        }
    }
}

/// `madpe` is absent.
pub const MADPE_NONE: u8 = 255;
/// `MauSrc.mem` values for a base-address-register destination.
pub const BAR_MEM0: u8 = 10;
pub const BAR_MEM1: u8 = 11;

/// Resolved write mask: kind 0 none, 1 OMR entry, 2 fixed pattern.
#[derive(Clone, Copy, Debug)]
pub struct MaskInfo {
    pub kind: u8,
    pub entry: u8,
    pub pattern: u8,
    pub ll: bool,
}

/// Builds a `MauLine` for one vector MAU expression (SDM 3.6.9.10 to 3.6.9.25).
///
/// Every list source, T, the three forwarding registers, the `e`/`r` input
/// options, `(u|d)` half selection, output rounding, write masks, zero-flush
/// masks and up to eight destinations are carried to the generic `mau_line`
/// kernel. Forms only the CPU model rejects also return `None`.
pub fn mau_line_from_expr(expr: &Expr, mask_state: MaskState) -> Option<MauLine> {
    let Op::Mau {
        prec: prec @ (Prec::D | Prec::F | Prec::G | Prec::H),
        matrix: false,
        kind,
        half,
        round,
    } = &expr.op
    else {
        return None;
    };
    // SDM 3.6.9.25 halves the output element width: double to single, single and
    // pseudo-single to half. The `fv*r` spelling is the wildcard for the `r` suffix.
    let (fa, fc, lanes) = match prec {
        Prec::D => (DOUBLE, DOUBLE, 1usize),
        Prec::F | Prec::G => (SINGLE, SINGLE, 2),
        Prec::H => (HALF, SINGLE, 4),
        _ => unreachable!(),
    };
    let kind_code = match kind {
        MauKind::Fma => 0u32,
        MauKind::Mul => 1,
        MauKind::Add => 2,
        MauKind::Passa => 3,
    };
    let half_code = match half {
        None => 0,
        Some('u') => 1,
        Some('d') => 2,
        _ => return None,
    };
    let zero = AluSrc::default();
    let (a_op, b_op, c_op, want) = match kind {
        MauKind::Fma => (expr.srcs.first()?, expr.srcs.get(1)?, expr.srcs.get(2)?, 3),
        MauKind::Mul => (expr.srcs.first()?, expr.srcs.get(1)?, &Operand::Nowrite, 2),
        MauKind::Add => (expr.srcs.first()?, &Operand::Nowrite, expr.srcs.get(1)?, 2),
        MauKind::Passa => (expr.srcs.first()?, &Operand::Nowrite, &Operand::Nowrite, 1),
    };
    if expr.srcs.len() != want || expr.dsts.is_empty() || expr.dsts.len() > 16 {
        return None;
    }
    let source = |op: &Operand, f| {
        let src = alu_source(op)?;
        if src.fixed != 0 || !source_options_fit(src, f, lanes) {
            return None;
        }
        Some(src)
    };
    let a = source(a_op, fa)?;
    let b = if matches!(kind, MauKind::Fma | MauKind::Mul) {
        source(b_op, fa)?
    } else {
        zero
    };
    let c = if matches!(kind, MauKind::Fma | MauKind::Add) {
        source(c_op, fc)?
    } else {
        zero
    };
    let single_line = expr.dsts.iter().any(has_explicit_mask);
    let mut dst = [AluDstDesc::default(); 16];
    for (i, operand) in expr.dsts.iter().enumerate() {
        dst[i] = alu_dst_desc(operand, mask_state, single_line)?;
    }
    let (flush_kind, flush_entry, flush_pattern, flush_ll) = alu_flush(expr);
    Some(MauLine {
        prec: alu_prec_code(Some(*prec)),
        kind: kind_code,
        half: half_code,
        round: *round as u32,
        a,
        b,
        c,
        ndst: expr.dsts.len() as u32,
        dst,
        flush_kind,
        flush_entry,
        flush_pattern,
        flush_ll,
    })
}

/// Whether an input operand's `e`/`r` option can produce `lanes` elements of
/// `f` from at most one 128-bit bus, matching the CPU's `unpack` inputs.
fn source_options_fit(src: AluSrc, f: crate::float::Fmt, lanes: usize) -> bool {
    let width = if src.ext != 0 {
        match lower_fmt(f) {
            Some(lower) => lower.width(),
            None => return false,
        }
    } else if src.rnd != 0 {
        match higher_fmt(f) {
            Some(higher) => higher.width(),
            None => return false,
        }
    } else {
        f.width()
    };
    width as usize * lanes <= 128
}

fn lower_fmt(f: crate::float::Fmt) -> Option<crate::float::Fmt> {
    if f == crate::float::DOUBLE {
        Some(crate::float::SINGLE)
    } else if f == crate::float::SINGLE {
        Some(crate::float::HALF)
    } else {
        None
    }
}

fn higher_fmt(f: crate::float::Fmt) -> Option<crate::float::Fmt> {
    if f == crate::float::HALF {
        Some(crate::float::SINGLE)
    } else if f == crate::float::SINGLE {
        Some(crate::float::DOUBLE)
    } else {
        None
    }
}

fn has_explicit_mask(op: &Operand) -> bool {
    matches!(
        op,
        Operand::Mem { mask: Some(_), .. }
            | Operand::Omr { mask: Some(_), .. }
            | Operand::Bar { mask: Some(_), .. }
    )
}

/// A complete vector-MAU line, passed by value to `mau_line`.
///
/// `prec` 0 D, 1 F, 2 G, 3 H; `kind` 0 FMA, 1 MUL, 2 ADD, 3 PASSA; `half`
/// 0 none, 1 upper PE half, 2 lower PE half. Sources use the ALU source
/// encoding (PE memory, T, mauf/aluf/mreadf) and destinations the ALU
/// destination encoding (PE memory, T, OMR, `$nowrite`) with masks.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct MauLine {
    pub prec: u32,
    pub kind: u32,
    pub half: u32,
    pub round: u32,
    pub a: AluSrc,
    pub b: AluSrc,
    pub c: AluSrc,
    pub ndst: u32,
    pub dst: [AluDstDesc; 16],
    pub flush_kind: u32,
    pub flush_entry: u32,
    pub flush_pattern: u32,
    pub flush_ll: u32,
}

/// ALU opcode ids shared with `vfma_kernel.cu`.
mod alu_op {
    pub const ZERO: u32 = 0;
    pub const IMM: u32 = 1;
    pub const MSL: u32 = 2;
    pub const MSR: u32 = 3;
    pub const PASSA: u32 = 4;
    pub const INC: u32 = 5;
    pub const DEC: u32 = 6;
    pub const NOT: u32 = 7;
    pub const LNOT: u32 = 8;
    pub const RSQRT: u32 = 9;
    pub const FLOOR: u32 = 10;
    pub const FTOI: u32 = 11;
    pub const MAX: u32 = 12;
    pub const MIN: u32 = 13;
    pub const PACKBIT: u32 = 14;
    pub const AND: u32 = 15;
    pub const OR: u32 = 16;
    pub const XOR: u32 = 17;
    pub const ADD: u32 = 18;
    pub const SUB: u32 = 19;
    pub const LSL: u32 = 20;
    pub const LSR: u32 = 21;
    pub const BSL: u32 = 22;
    pub const BSR: u32 = 23;
    pub const RELU: u32 = 24;
    pub const RELU0: u32 = 25;
    pub const RELU1: u32 = 26;
    pub const RELU2: u32 = 27;
    pub const RELU3: u32 = 28;
    pub const LRELUD: u32 = 29;
    pub const LRELUO: u32 = 30;
    pub const ILRELUD: u32 = 31;
    pub const BFN: u32 = 32;
    pub const BFE: u32 = 33;
}

fn alu_op_id(name: crate::vsm::AluOp) -> u32 {
    use crate::vsm::AluOp as A;
    match name {
        A::Msl => alu_op::MSL,
        A::Msr => alu_op::MSR,
        A::Passa => alu_op::PASSA,
        A::Inc => alu_op::INC,
        A::Dec => alu_op::DEC,
        A::Not => alu_op::NOT,
        A::Lnot => alu_op::LNOT,
        A::Rsqrt => alu_op::RSQRT,
        A::Floor => alu_op::FLOOR,
        A::Ftoi => alu_op::FTOI,
        A::Max => alu_op::MAX,
        A::Min => alu_op::MIN,
        A::Packbit => alu_op::PACKBIT,
        A::And => alu_op::AND,
        A::Or => alu_op::OR,
        A::Xor => alu_op::XOR,
        A::Add => alu_op::ADD,
        A::Sub => alu_op::SUB,
        A::Lsl => alu_op::LSL,
        A::Lsr => alu_op::LSR,
        A::Bsl => alu_op::BSL,
        A::Bsr => alu_op::BSR,
        A::Relu => alu_op::RELU,
        A::Relu0 => alu_op::RELU0,
        A::Relu1 => alu_op::RELU1,
        A::Relu2 => alu_op::RELU2,
        A::Relu3 => alu_op::RELU3,
        A::Lrelud => alu_op::LRELUD,
        A::Lreluo => alu_op::LRELUO,
        A::Ilrelud => alu_op::ILRELUD,
        A::Bfn => alu_op::BFN,
        A::Bfe => alu_op::BFE,
    }
}

/// Precision code shared with `vfma_kernel.cu`: 0 D, 1 F, 2 G, 3 H, 4 L, 5 I, 6 S, 7 none.
fn alu_prec_code(prec: Option<Prec>) -> u32 {
    match prec {
        Some(Prec::D) => 0,
        Some(Prec::F) => 1,
        Some(Prec::G) => 2,
        Some(Prec::H) => 3,
        Some(Prec::L) => 4,
        Some(Prec::I) => 5,
        Some(Prec::S) => 6,
        None => 7,
    }
}

/// A resolved ALU input. `mem` 0..3 are LM0, LM1, GRF0 and GRF1, 4 is mauf, 5 is aluf,
/// 6 is T and 8 is mreadf. `fixed` is nonzero for table 3.5 operands.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default)]
pub struct AluSrc {
    pub mem: u32,
    pub wl: u32,
    pub base: [u32; 4],
    pub rnd: u32,
    /// 1 l2bid, 2 l1bid, 3 mabid, 4 peid, 5 subpeid, 6 msb1.
    pub fixed: u32,
    pub neg: u32,
    pub ext: u32,
    /// `t`: add the cycle's T register word to the address.
    pub t_indirect: u32,
    /// `j<madpe>` + 1, or 0 when absent.
    pub madpe: u32,
}

/// A resolved ALU destination: 0 PE memory, 1 T, 2 OMR, 3 `$nowrite`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default)]
pub struct AluDstDesc {
    pub kind: u32,
    pub mem: u32,
    pub wl: u32,
    pub base: [u32; 4],
    pub entry: u32,
    pub mask_kind: u32,
    pub mask_entry: u32,
    pub mask_pattern: u32,
    pub mask_ll: u32,
    pub t_indirect: u32,
    pub madpe: u32,
}

/// The complete description of one ALU or block-float line, passed by value to CUDA.
///
/// All fields are `u32` so the Rust and CUDA layouts agree without padding. `a`/`b` carry the
/// first/second input, `dst[..ndst]` the destinations, and the `flush_*` fields the zero-flush
/// mask of SDM 3.6.2.2.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default)]
pub struct AluDesc {
    pub op: u32,
    pub prec: u32,
    pub unsigned: u32,
    /// Mantissa length of `hbfn/<n>` and `hbfe/<n>`.
    pub arg: u32,
    pub imm: u32,
    pub imm_u: u32,
    pub a: AluSrc,
    pub b: AluSrc,
    pub ndst: u32,
    pub dst: [AluDstDesc; 16],
    pub flush_kind: u32,
    pub flush_entry: u32,
    pub flush_pattern: u32,
    pub flush_ll: u32,
}

pub type AluLine = AluDesc;
pub type BfnLine = AluDesc;

/// Converts a stored `madpe` byte (255 = absent) to the kernel's -1 form.
fn madpe_arg(madpe: u8) -> i32 {
    if madpe == MADPE_NONE {
        -1
    } else {
        madpe as i32
    }
}

fn fixed_code(kind: FixedKind) -> u32 {
    match kind {
        FixedKind::L2bid => 1,
        FixedKind::L1bid => 2,
        FixedKind::Mabid => 3,
        FixedKind::Peid => 4,
        FixedKind::Subpeid => 5,
        FixedKind::Msb1 => 6,
    }
}

/// Resolves one ALU input operand. `neg`/`ext` are carried for completeness but are no-ops for
/// ALU instructions in the CPU model (SDM 3.6.12 defines only the `r` option), and the kernel
/// treats them the same way.
fn alu_source(op: &Operand) -> Option<AluSrc> {
    let mut src = AluSrc::default();
    match op {
        Operand::Fixed(kind) => {
            src.mem = 0;
            src.wl = 1;
            src.fixed = fixed_code(*kind);
            return Some(src);
        }
        Operand::Forward {
            kind,
            neg,
            ext,
            rnd,
        } => {
            src.mem = match kind {
                FwdKind::Mauf => 4,
                FwdKind::Aluf => 5,
                FwdKind::Mreadf => 8,
                FwdKind::Lbf => 12,
            };
            src.wl = 4;
            src.neg = *neg as u32;
            src.ext = *ext as u32;
            src.rnd = *rnd as u32;
            return Some(src);
        }
        Operand::Mem {
            mem,
            wl,
            addr,
            neg,
            ext,
            rnd,
            ..
        } => {
            if !matches!(wl, 1 | 2 | 4) {
                return None;
            }
            if *mem == MemKind::T {
                src.mem = 6;
                src.wl = 4;
            } else {
                src.mem = match mem {
                    MemKind::Lm0 => 0,
                    MemKind::Lm1 => 1,
                    MemKind::Grf0 => 2,
                    MemKind::Grf1 => 3,
                    _ => return None,
                };
                src.wl = *wl as u32;
                src.base = addr.cycles;
            }
            src.neg = *neg as u32;
            src.ext = *ext as u32;
            src.rnd = *rnd as u32;
            src.t_indirect = addr.t_indirect as u32;
            src.madpe = addr.madpe.map_or(0, |m| m as u32 + 1);
            Some(src)
        }
        _ => None,
    }
}

/// Encodes a mask selector as (kind, entry, pattern, ll).
fn mask_selector_fields(sel: Option<MaskSel>) -> (u32, u32, u32, u32) {
    match sel {
        None => (0, 0, 0, 0),
        Some(MaskSel {
            ll,
            source: MaskSource::Entry(entry),
        }) => (1, entry as u32, 0, ll as u32),
        Some(MaskSel {
            ll,
            source: MaskSource::Pattern(pattern),
        }) => (
            2,
            0,
            pattern
                .iter()
                .enumerate()
                .fold(0u32, |acc, (i, on)| acc | ((*on as u32) << i)),
            ll as u32,
        ),
    }
}

/// Resolves the write mask of one destination. `single_line` is the line-wide flag of SDM
/// 3.6.2.1: when any destination carries an explicit mask, multi-line mask directives do not
/// apply anywhere in that line.
fn resolve_dst_mask(
    op: &Operand,
    state: MaskState,
    single_line: bool,
) -> Option<(u32, u32, u32, u32)> {
    let (explicit, target) = match op {
        Operand::Mem { mem, mask, .. } => (
            *mask,
            match mem {
                MemKind::Lm0 => state.targets.lm0,
                MemKind::Lm1 => state.targets.lm1,
                MemKind::Grf0 => state.targets.grf0,
                MemKind::Grf1 => state.targets.grf1,
                MemKind::T => state.targets.t,
                _ => false,
            },
        ),
        Operand::Bar { lm1, mask, .. } => (
            *mask,
            if *lm1 {
                state.targets.lm1
            } else {
                state.targets.lm0
            },
        ),
        Operand::Omr { mask, .. } => (*mask, state.targets.mask_reg),
        _ => (None, false),
    };
    let directive = if !single_line && target && state.entry != 0 {
        Some(MaskSel {
            ll: state.wl == 4,
            source: MaskSource::Entry(state.entry),
        })
    } else {
        None
    };
    Some(mask_selector_fields(explicit.or(directive)))
}

fn alu_dst_desc(op: &Operand, state: MaskState, single_line: bool) -> Option<AluDstDesc> {
    let (kind, mem, wl, base, entry, t_indirect, madpe) = match op {
        Operand::Mem {
            mem: MemKind::T, ..
        } => (1, 0, 4, [0; 4], 0, 0, 0),
        Operand::Mem {
            mem,
            wl,
            addr,
            ..
        } => {
            if !matches!(wl, 1 | 2 | 4) {
                return None;
            }
            let mem = match mem {
                MemKind::Lm0 => 0,
                MemKind::Lm1 => 1,
                MemKind::Grf0 => 2,
                MemKind::Grf1 => 3,
                _ => return None,
            };
            (
                0,
                mem,
                *wl as u32,
                addr.cycles,
                0,
                addr.t_indirect as u32,
                addr.madpe.map_or(0, |m| m as u32 + 1),
            )
        }
        Operand::Bar { lm1, wl, .. } => (
            4,
            *lm1 as u32,
            *wl as u32,
            [0; 4],
            0,
            0,
            0,
        ),
        Operand::Omr { entry, .. } => {
            if !(1..=15).contains(entry) {
                return None;
            }
            (2, 0, 0, [0; 4], *entry as u32, 0, 0)
        }
        Operand::Nowrite => (3, 0, 0, [0; 4], 0, 0, 0),
        _ => return None,
    };
    let (mask_kind, mask_entry, mask_pattern, mask_ll) = resolve_dst_mask(op, state, single_line)?;
    Some(AluDstDesc {
        kind,
        mem,
        wl,
        base,
        entry,
        mask_kind,
        mask_entry,
        mask_pattern,
        mask_ll,
        t_indirect,
        madpe,
    })
}

fn alu_flush(expr: &Expr) -> (u32, u32, u32, u32) {
    mask_selector_fields(expr.flush)
}

/// Builds the descriptor of one ALU expression. Covers every opcode of SDM 3.6.12 that the
/// parser accepts except `bfn`/`bfe`, which are built by `bfn_line_from_expr`.
pub fn alu_line_from_expr(expr: &Expr, mask_state: MaskState) -> Option<AluLine> {
    let (op, prec, unsigned, need_b, has_source, imm, imm_u) = match &expr.op {
        Op::Zero => (alu_op::ZERO, None, false, false, false, 0, false),
        Op::Imm { value, u } => (alu_op::IMM, None, false, false, false, *value, *u),
        Op::Alu {
            name: crate::vsm::AluOp::Bfn | crate::vsm::AluOp::Bfe,
            ..
        } => return None,
        Op::Alu {
            name,
            prec,
            unsigned,
            ..
        } => (alu_op_id(*name), *prec, *unsigned, name.inputs() == 2, true, 0, false),
        _ => return None,
    };
    if has_source {
        if expr.srcs.len() != if need_b { 2 } else { 1 } {
            return None;
        }
    } else if !expr.srcs.is_empty() {
        return None;
    }
    if expr.dsts.is_empty() || expr.dsts.len() > 16 {
        return None;
    }
    let a = if has_source {
        alu_source(&expr.srcs[0])?
    } else {
        AluSrc::default()
    };
    let b = if need_b {
        alu_source(&expr.srcs[1])?
    } else {
        AluSrc::default()
    };
    let single_line = expr.dsts.iter().any(|d| {
        matches!(
            d,
            Operand::Mem { mask: Some(_), .. }
                | Operand::Omr { mask: Some(_), .. }
                | Operand::Bar { mask: Some(_), .. }
        )
    });
    let mut dst = [AluDstDesc::default(); 16];
    for (i, operand) in expr.dsts.iter().enumerate() {
        dst[i] = alu_dst_desc(operand, mask_state, single_line)?;
    }
    let (flush_kind, flush_entry, flush_pattern, flush_ll) = alu_flush(expr);
    Some(AluDesc {
        op,
        prec: alu_prec_code(prec),
        unsigned: unsigned as u32,
        arg: 0,
        imm,
        imm_u: imm_u as u32,
        a,
        b,
        ndst: expr.dsts.len() as u32,
        dst,
        flush_kind,
        flush_entry,
        flush_pattern,
        flush_ll,
    })
}

/// Builds the descriptor of a `bfn` or `bfe` expression (SDM 3.6.12.12) with the
/// default (no) write-mask directive.
pub fn bfn_line_from_expr(expr: &Expr) -> Option<BfnLine> {
    bfn_line_from_expr_state(expr, MaskState::default())
}

/// Builds the descriptor of a `bfn`/`bfe` expression with the current `mask` directive.
pub fn bfn_line_from_expr_state(expr: &Expr, mask_state: MaskState) -> Option<BfnLine> {
    let Op::Alu {
        name,
        prec,
        arg,
        ..
    } = &expr.op
    else {
        return None;
    };
    let (op, prec) = match (name, prec) {
        (crate::vsm::AluOp::Bfn, Some(prec @ (Prec::D | Prec::F | Prec::G | Prec::H))) => {
            (alu_op::BFN, *prec)
        }
        (crate::vsm::AluOp::Bfe, Some(prec @ Prec::H)) => (alu_op::BFE, *prec),
        _ => return None,
    };
    let arg = arg.unwrap_or(0);
    if prec != Prec::H && arg != 0 {
        return None;
    }
    // The SDM defines 6..9 mantissa bits for the half-precision forms.
    if prec == Prec::H && arg != 0 && !(6..=9).contains(&arg) {
        return None;
    }
    if expr.srcs.len() != 1 || expr.dsts.is_empty() || expr.dsts.len() > 16 {
        return None;
    }
    let single_line = expr.dsts.iter().any(|d| {
        matches!(
            d,
            Operand::Mem { mask: Some(_), .. }
                | Operand::Omr { mask: Some(_), .. }
                | Operand::Bar { mask: Some(_), .. }
        )
    });
    let mut dst = [AluDstDesc::default(); 16];
    for (i, operand) in expr.dsts.iter().enumerate() {
        dst[i] = alu_dst_desc(operand, mask_state, single_line)?;
    }
    let (flush_kind, flush_entry, flush_pattern, flush_ll) = alu_flush(expr);
    Some(AluDesc {
        op,
        prec: alu_prec_code(Some(prec)),
        unsigned: 0,
        arg: arg as u32,
        imm: 0,
        imm_u: 0,
        a: alu_source(&expr.srcs[0])?,
        b: AluSrc::default(),
        ndst: expr.dsts.len() as u32,
        dst,
        flush_kind,
        flush_entry,
        flush_pattern,
        flush_ll,
    })
}

/// One PE destination of an L1BM-to-PE read.
#[derive(Clone, Copy, Debug)]
pub struct L1Dst {
    pub dst: MauSrc,
    pub mask: MaskInfo,
}

const NO_MASK: MaskInfo = MaskInfo {
    kind: 0,
    entry: 0,
    pattern: 0,
    ll: false,
};

fn empty_l1_dst() -> L1Dst {
    L1Dst {
        dst: MauSrc {
            mem: 0,
            wl: 0,
            base: [0; 4],
            neg: false,
            ..MauSrc::default()
        },
        mask: NO_MASK,
    }
}

fn mask_info_of(sel: MaskSel) -> MaskInfo {
    match sel.source {
        MaskSource::Entry(entry) => MaskInfo {
            kind: 1,
            entry,
            pattern: 0,
            ll: sel.ll,
        },
        MaskSource::Pattern(p) => MaskInfo {
            kind: 2,
            entry: 0,
            pattern: p
                .iter()
                .enumerate()
                .fold(0u8, |acc, (i, &on)| acc | ((on as u8) << i)),
            ll: sel.ll,
        },
    }
}

/// An L1BM-to-PE read (SDM 3.6.8.6 to 3.6.8.9, 3.6.8.14, 3.6.8.15 and 3.6.8.20).
///
/// `addr` is `None` when the operand is the turnaround register `$lbi`.
/// Every PE destination carries its resolved single-line or directive mask,
/// and `flush` is the `/<mask>` zero-flush option of the expression.
#[derive(Clone, Copy, Debug)]
pub struct L1ReadLine {
    /// 0 Mbcast, 1 Distrib, 2 Pbcast, 3 M4bcast.
    pub op: u8,
    pub addr: Option<u32>,
    pub mabdiff: i16,
    /// Access length of the L1BM operand in long words (2 or 4).
    pub wl: u8,
    pub ndst: u8,
    pub dsts: [L1Dst; 4],
    pub flush: MaskInfo,
}

pub fn l1_read_line_from_expr(expr: &Expr, mask_state: MaskState) -> Option<L1ReadLine> {
    let Op::L1(op) = &expr.op else {
        return None;
    };
    let (kind, mabdiff) = match op {
        L1Op::Mbcast => (0u8, 0i16),
        L1Op::Distrib { mabdiff } => (1u8, *mabdiff),
        L1Op::Pbcast => (2u8, 0i16),
        L1Op::M4bcast => (3u8, 0i16),
        _ => return None,
    };
    let (wl, addr) = match expr.srcs.first()? {
        Operand::L1bm { wl, addr } => (*wl, *addr),
        _ => return None,
    };
    if wl != 2 && wl != 4 {
        return None;
    }
    if expr.dsts.is_empty() || expr.dsts.len() > 4 {
        return None;
    }
    let single_line = expr.dsts.iter().any(|d| {
        matches!(
            d,
            Operand::Mem { mask: Some(_), .. } | Operand::Bar { mask: Some(_), .. }
        )
    });
    let mut dsts = [empty_l1_dst(); 4];
    for (i, d) in expr.dsts.iter().enumerate() {
        let dst = if matches!(d, Operand::Nowrite) {
            MauSrc {
                mem: 13,
                wl: 0,
                base: [0; 4],
                neg: false,
                ..MauSrc::default()
            }
        } else if let Operand::Bar { lm1, .. } = d {
            MauSrc {
                mem: BAR_MEM0 + *lm1 as u8,
                wl: 1,
                base: [0; 4],
                neg: false,
                ..MauSrc::default()
            }
        } else {
            mem_source(d, false, true)?
        };
        dsts[i] = L1Dst {
            dst,
            mask: resolve_mask(d, mask_state, single_line),
        };
    }
    let flush = expr.flush.map(mask_info_of).unwrap_or(NO_MASK);
    Some(L1ReadLine {
        op: kind,
        addr,
        mabdiff,
        wl,
        ndst: expr.dsts.len() as u8,
        dsts,
        flush,
    })
}

/// A PE-to-L1BM transfer: `l1bmm@`, `l1bmm4@`, `l1bmr`, `l1bmr4` and
/// `l1bmd` (gather).
#[derive(Clone, Copy, Debug)]
pub struct L1WriteLine {
    /// 0 Mwrite, 1 Gather, 2 M4write, 3 Reduce (16x1), 4 Reduce4 (4x4).
    pub op: u8,
    pub mab: u8,
    pub mabdiff: i16,
    /// `None` writes only the turnaround register `$lbi`.
    pub addr: Option<u32>,
    /// Access length of the L1BM operand in long words (2 or 4).
    pub wl: u8,
    pub src: MauSrc,
    /// Whether the PE operand is two long words (SDM 3.6.8.3).
    pub two_src: bool,
    pub ext: bool,
    pub round: bool,
    /// Element width of the RRN in bits (16, 32 or 64).
    pub bits: u32,
    /// RRN kind: 0 fadd, 1 max, 2 min, 3 iadd, 4 band, 5 and, 6 bor, 7 or.
    pub rrn: u8,
    /// Zero-flush mask applied to the PE source bus.
    pub flush: MaskInfo,
    /// Cycles to run (bit c for cycle c, normally 0xf). A word whose PE and L2BM parts both
    /// write L1BM runs them one cycle at a time (see `program::interleave_l1bm_writes`).
    pub cycles: u8,
}

/// Builds the source side of an L1BM write. Unlike `mem_source` this accepts
/// the `e` precision-extension option, which only L1BM reductions use.
fn l1_write_source(op: &Operand) -> Option<MauSrc> {
    if let Operand::Forward { kind, .. } = op {
        let mem = match kind {
            FwdKind::Mauf => 4,
            FwdKind::Aluf => 5,
            FwdKind::Mreadf => 8,
            FwdKind::Lbf => 12,
        };
        return Some(MauSrc {
            mem,
            wl: 4,
            base: [0; 4],
            neg: false,
            ..MauSrc::default()
        });
    }
    let Operand::Mem {
        mem,
        wl,
        addr,
        neg: false,
        rnd: false,
        mask: None,
        ..
    } = op
    else {
        return None;
    };
    if !matches!(wl, 1 | 2 | 4) {
        return None;
    }
    let mem = match mem {
        MemKind::Lm0 => 0,
        MemKind::Lm1 => 1,
        MemKind::Grf0 => 2,
        MemKind::Grf1 => 3,
        MemKind::T => 6,
        _ => return None,
    };
    Some(MauSrc {
        mem,
        wl: *wl,
        base: addr.cycles,
        neg: false,
        t_indirect: addr.t_indirect,
        madpe: addr.madpe.unwrap_or(MADPE_NONE),
    })
}

pub fn l1_write_line_from_expr(expr: &Expr) -> Option<L1WriteLine> {
    let (op, mab, mabdiff, reduction) = match &expr.op {
        Op::L1(L1Op::Mwrite { mab }) if *mab < 16 => (0u8, *mab, 0i16, None),
        Op::L1(L1Op::Gather { mabdiff }) => (1u8, 0u8, *mabdiff, None),
        Op::L1(L1Op::M4write { mab }) if *mab < 4 => (2u8, *mab, 0i16, None),
        Op::L1(L1Op::Reduce { rrn, round }) => (3u8, 0u8, 0i16, Some((*rrn, *round))),
        Op::L1(L1Op::Reduce4 { rrn, round }) => (4u8, 0u8, 0i16, Some((*rrn, *round))),
        _ => return None,
    };
    let (wl, addr) = match expr.dsts.first()? {
        Operand::L1bm { wl, addr } => (*wl, *addr),
        _ => return None,
    };
    if wl != 2 && wl != 4 {
        return None;
    }
    let src_op = expr.srcs.first()?;
    let src = l1_write_source(src_op)?;
    let two_src = src.wl == 4;
    let mut ext = matches!(src_op, Operand::Mem { ext: true, .. });
    let mut round = false;
    let mut bits = 32u32;
    let mut rrn = 0u8;
    if let Some((r, rnd)) = reduction {
        bits = r.bits();
        rrn = mv_rrn_code(r);
        round = rnd;
        // Half-precision fadd is single-precision fadd with `e` and `r`
        // (SDM 3.6.8.5).
        if r.prec == 'h' && r.op == RrnOp::Fadd {
            bits = 32;
            rrn = 0;
            ext = true;
            round = true;
        }
    }
    Some(L1WriteLine {
        op,
        mab,
        mabdiff,
        addr,
        wl,
        src,
        two_src,
        ext,
        round,
        bits,
        rrn,
        flush: expr.flush.map(mask_info_of).unwrap_or(NO_MASK),
        cycles: 0xf,
    })
}

/// The PE-to-L1BM transfer of zero that a turnaround-only step makes into `$lbi` (MSB plane 0,
/// LSB plane kept; `Machine::step`), as an L1BM write to run after the step's expressions, or
/// `None` if the step is not turnaround-only or is a noforward step. It is a one-long-word
/// gather into `$lbi` (every MAB, so all 64 MSB positions) with a zero-flush of every cycle.
pub fn turnaround_zero_line(exprs: &[Expr]) -> Option<L1WriteLine> {
    let reads_lbi = exprs
        .iter()
        .any(|e| matches!(e.srcs.first(), Some(Operand::L1bm { addr: None, .. })));
    let transfers = exprs
        .iter()
        .any(|e| matches!(e.op, Op::L1(_)) && matches!(e.dsts.first(), Some(Operand::L1bm { .. })));
    if !reads_lbi || transfers || exprs.iter().any(|e| matches!(e.op, Op::Noforward)) {
        return None;
    }
    let lines = crate::vsm::parse("l1bmd/0000 $lr0v $lbi").ok()?;
    let crate::vsm::Line::Pe(zero) = &lines.first()?.1 else {
        return None;
    };
    l1_write_line_from_expr(&zero[0])
}

/// Device memory of an MV operand: 0 PDM, 1 DRAM, 2 L2BM. A group or l2b of
/// `MV_GROUP_NONE` means that the operand did not name one (CPU: all groups,
/// or the first group depending on the opcode; see `mv_line_from_mv`).
#[derive(Clone, Copy, Debug)]
pub struct MvRef {
    pub mem: u8,
    pub group: u8,
    pub l2b: u8,
    pub addr: u64,
    /// `$di...`: the address is a DAR entry, not a DRAM long word address.
    pub indirect: bool,
}

const MV_GROUP_NONE: u8 = 255;
const MV_MODE_P: u8 = 0;
const MV_MODE_B_PDM: u8 = 1;
const MV_MODE_B_DRAM: u8 = 2;
const MV_MODE_B2: u8 = 3;
const MV_MODE_D_PDM_L2: u8 = 4;
const MV_MODE_D_L2_PDM: u8 = 5;
const MV_MODE_D_PDM_DRAM: u8 = 6;
const MV_MODE_D_DRAM_PDM: u8 = 7;
const MV_MODE_B4: u8 = 8;
const MV_MODE_R_PDM: u8 = 9;
const MV_MODE_R_DRAM: u8 = 10;
const MV_MODE_R2: u8 = 11;
const MV_MODE_R4: u8 = 12;
const MV_MODE_NOP: u8 = 13;

/// A resolved MV statement for the device kernel.
#[derive(Clone, Copy, Debug)]
pub struct MvLine {
    pub mode: u8,
    pub size: u64,
    pub src: MvRef,
    pub dst: MvRef,
    pub parallel: bool,
    /// `mvp` with source and destination in the same memory level and group:
    /// all reads must happen before the writes, so the transfer is staged.
    pub snapshot: bool,
    pub rrn_op: u8,
    pub rrn_bits: u8,
    /// `nd<N>` DAR entry reuse count; 0 means omitted (unbounded).
    pub nd: u64,
}

fn mv_ref(op: MvOperand) -> Option<MvRef> {
    let group = |g: Option<u8>| -> Option<u8> {
        match g {
            Some(g) if (g as usize) < crate::mv::GROUPS => Some(g),
            Some(_) => None,
            None => Some(MV_GROUP_NONE),
        }
    };
    match op {
        MvOperand::Pdm { addr, group: g } => Some(MvRef {
            mem: 0,
            group: group(g)?,
            l2b: 0,
            addr,
            indirect: false,
        }),
        MvOperand::Dram {
            addr,
            group: g,
            indirect,
        } => Some(MvRef {
            mem: 1,
            group: group(g)?,
            l2b: 0,
            addr,
            indirect,
        }),
        MvOperand::L2bm {
            addr,
            group: g,
            l2b,
        } => {
            let l2b = match l2b {
                Some(c) if c < 2 => c,
                Some(_) => return None,
                None => 0,
            };
            Some(MvRef {
                mem: 2,
                group: group(g)?,
                l2b,
                addr,
                indirect: false,
            })
        }
    }
}

fn rrn_code(op: Rrn) -> (u8, u8) {
    let code = match op.op {
        RrnOp::Fadd => 0,
        RrnOp::Max => 1,
        RrnOp::Min => 2,
        RrnOp::Iadd => 3,
        RrnOp::Band => 4,
        RrnOp::And => 5,
        RrnOp::Bor => 6,
        RrnOp::Or => 7,
    };
    (code, op.bits() as u8)
}

/// Builds the kernel descriptor for an MV statement. Returns `None` for
/// indirect DRAM access and for operand combinations the kernel does not
/// implement (the CPU rejects some of these too).
pub fn mv_line_from_mv(mv: &Mv) -> Option<MvLine> {
    if mv.kind == MvKind::Nop {
        let none = MvRef {
            mem: 0,
            group: MV_GROUP_NONE,
            l2b: 0,
            addr: 0,
            indirect: false,
        };
        return Some(MvLine {
            mode: MV_MODE_NOP,
            size: 0,
            src: none,
            dst: none,
            parallel: false,
            snapshot: false,
            rrn_op: 0,
            rrn_bits: 0,
            nd: 0,
        });
    }
    if mv.size == 0 {
        // The emulator stops with "nw should be larger than 0"; the CPU reports it too.
        return None;
    }
    let (src_op, dst_op) = (mv.src?, mv.dst?);
    let src = mv_ref(src_op)?;
    let dst = mv_ref(dst_op)?;
    // The CPU does `size / 64` blocks of 64 long words; a smaller remainder is ignored.
    let size = (mv.size / 64) * 64;
    let nd = mv.nd.unwrap_or(0) as u64;
    let line = |mode, size, src, dst, parallel, snapshot, (rrn_op, rrn_bits)| MvLine {
        mode,
        size,
        src,
        dst,
        parallel,
        snapshot,
        rrn_op,
        rrn_bits,
        nd,
    };
    match mv.kind {
        MvKind::Nop => None,
        MvKind::P => {
            let (parallel, size) = match (src.group, dst.group) {
                (MV_GROUP_NONE, MV_GROUP_NONE) => (true, size),
                (MV_GROUP_NONE, _) | (_, MV_GROUP_NONE) => return None,
                _ => (false, size),
            };
            // The CPU defaults a missing L2B number to 0 for both operands.
            let snapshot = src.mem == dst.mem
                && src.group == dst.group
                && (src.mem != 2 || src.l2b == dst.l2b);
            Some(line(MV_MODE_P, size, src, dst, parallel, snapshot, (0, 0)))
        }
        MvKind::B => match src.mem {
            0 if dst.mem == 2 => Some(line(
                MV_MODE_B_PDM,
                size,
                MvRef {
                    group: if src.group == MV_GROUP_NONE { 0 } else { src.group },
                    ..src
                },
                // The CPU ignores the destination groups and writes every L2BM.
                MvRef { mem: 2, group: 0, l2b: 0, ..dst },
                false,
                false,
                (0, 0),
            )),
            1 if dst.mem == 2 => Some(line(
                MV_MODE_B_DRAM,
                size,
                MvRef { group: 0, ..src },
                MvRef { mem: 2, group: 0, l2b: 0, ..dst },
                false,
                false,
                (0, 0),
            )),
            _ => None,
        },
        MvKind::B2 if src.mem == 1 && dst.mem == 2 => Some(line(
            MV_MODE_B2,
            size,
            MvRef { group: 0, ..src },
            MvRef { mem: 2, group: 0, l2b: 0, ..dst },
            false,
            false,
            (0, 0),
        )),
        MvKind::B4 if src.mem == 1 && dst.mem == 2 => Some(line(
            MV_MODE_B4,
            size,
            MvRef { group: 0, ..src },
            MvRef { mem: 2, group: 0, l2b: 0, ..dst },
            false,
            false,
            (0, 0),
        )),
        MvKind::D => {
            let (mode, src, dst) = match (src.mem, dst.mem) {
                (0, 2) => (
                    MV_MODE_D_PDM_L2,
                    MvRef { group: if src.group == MV_GROUP_NONE { 0 } else { src.group }, ..src },
                    MvRef { mem: 2, group: 0, l2b: 0, ..dst },
                ),
                (2, 0) => (
                    MV_MODE_D_L2_PDM,
                    MvRef { mem: 2, group: 0, l2b: 0, ..src },
                    MvRef { group: if dst.group == MV_GROUP_NONE { 0 } else { dst.group }, ..dst },
                ),
                (0, 1) => (
                    MV_MODE_D_PDM_DRAM,
                    MvRef { group: if src.group == MV_GROUP_NONE { 0 } else { src.group }, ..src },
                    MvRef { group: 0, ..dst },
                ),
                (1, 0) => (
                    MV_MODE_D_DRAM_PDM,
                    MvRef { group: 0, ..src },
                    MvRef { group: if dst.group == MV_GROUP_NONE { 0 } else { dst.group }, ..dst },
                ),
                _ => return None,
            };
            Some(line(mode, size, src, dst, false, false, (0, 0)))
        }
        MvKind::R2(op) if src.mem == 2 && matches!(dst.mem, 0 | 1) => Some(line(
            MV_MODE_R2,
            size,
            MvRef { mem: 2, group: 0, l2b: 0, ..src },
            dst,
            false,
            false,
            rrn_code(op),
        )),
        MvKind::R(op) if src.mem == 2 && matches!(dst.mem, 0 | 1) => {
            let (mode, dst) = if dst.mem == 0 {
                (
                    MV_MODE_R_PDM,
                    MvRef { group: if dst.group == MV_GROUP_NONE { 0 } else { dst.group }, ..dst },
                )
            } else {
                (MV_MODE_R_DRAM, MvRef { group: 0, ..dst })
            };
            Some(line(
                mode,
                size,
                MvRef { mem: 2, group: 0, l2b: 0, ..src },
                dst,
                false,
                false,
                rrn_code(op),
            ))
        }
        MvKind::R4(op) if src.mem == 2 && dst.mem == 1 => Some(line(
            MV_MODE_R4,
            size,
            MvRef { mem: 2, group: 0, l2b: 0, ..src },
            MvRef { group: 0, ..dst },
            false,
            false,
            rrn_code(op),
        )),
        _ => None,
    }
}

impl MvLine {
    /// Upper bound of the device DRAM this statement can touch on either side.
    /// Every data flow stays below `addr + size` (the widest is a plain `mvp`
    /// or `mvb2`); the kernel and host range check use this same bound.
    pub fn dram_longs_needed(&self) -> u64 {
        let mut need = 1;
        for r in [self.src, self.dst] {
            if r.mem == 1 && !r.indirect {
                need = need.max(r.addr.saturating_add(self.size));
            }
        }
        need
    }

    /// Whether either DRAM side uses a DAR entry (`$di`). Such statements need
    /// a device DRAM capacity that cannot be derived from the statement alone.
    pub fn uses_indirect(&self) -> bool {
        (self.src.mem == 1 && self.src.indirect) || (self.dst.mem == 1 && self.dst.indirect)
    }

    /// Scratch long words needed by the two-pass snapshot of an overlapping `mvp`.
    pub fn scratch_longs_needed(&self) -> u64 {
        if self.snapshot {
            self.size * if self.parallel { 4 } else { 1 }
        } else {
            0
        }
    }

    fn threads(&self) -> u64 {
        match self.mode {
            MV_MODE_P => self.size * if self.parallel { 4 } else { 1 },
            MV_MODE_B2 => self.size * 4,
            MV_MODE_D_PDM_L2 | MV_MODE_D_L2_PDM => self.size * 8,
            MV_MODE_B4 | MV_MODE_R4 => self.size * 2,
            MV_MODE_R2 => self.size * if self.dst.group == MV_GROUP_NONE { 4 } else { 1 },
            MV_MODE_NOP => 0,
            _ => self.size,
        }
    }
}

/// An L2BM transfer: op 0 Distrib (L2 to L1), 1 Bcast (L2 to L1), 2 FromL1b (L1 to L2).
#[derive(Clone, Copy, Debug)]
pub struct L2Line {
    pub op: u8,
    pub a0: u32,
    pub a1: u32,
    pub l1b: u8,
    pub mask: u8,
    /// L2B number of `l2bmdars` (0 or 1).
    pub l2b: u8,
    /// Cycles of an L2BM-to-L1BM transfer to run (bit c for cycle c, normally 0xf; see
    /// `L1WriteLine::cycles`). Other ops run every cycle.
    pub cycles: u8,
}

/// Tracks runs of consecutive `l2bmdars` words (`Blocks::l2_dar`): in a later word of a run
/// the official emulator keeps the DAR write address, the DAR buffer read address and the L2B
/// of the first word. m words keep a run, every other j word ends it. Call `step` for every PE
/// line (before its expressions), `end` for every nop line, and `apply` to every `L2Line`.
#[derive(Clone, Copy, Debug, Default)]
pub struct DarsRun(Option<u8>);

impl DarsRun {
    pub fn step(&mut self, exprs: &[Expr]) {
        if !exprs.iter().any(|e| matches!(e.op, Op::L2(L2Op::Dars))) {
            self.0 = None;
        }
    }

    pub fn end(&mut self) {
        self.0 = None;
    }

    /// Turns an `l2bmdars` line after the first of a run into one that keeps the DAR addresses
    /// (`a1` = `u32::MAX`, see `l2_line_body`) and reads the first word's L2B.
    pub fn apply(&mut self, l: &mut L2Line) {
        if l.op != 5 {
            return;
        }
        match self.0 {
            Some(first) => {
                l.l2b = first;
                l.a1 = u32::MAX;
            }
            None => self.0 = Some(l.l2b),
        }
    }
}

pub fn l2_line_from_expr(expr: &Expr) -> Option<L2Line> {
    let Op::L2(op) = &expr.op else {
        return None;
    };
    let addr_of = |op: &Operand| -> Option<u32> {
        match op {
            Operand::L2bm { addr, .. } => Some(*addr),
            // `$lbi` is L1BM address 0 here (CPU: Blocks::l2).
            Operand::L1bm { addr, .. } => Some(addr.unwrap_or(0)),
            _ => None,
        }
    };
    if *op == L2Op::Dars {
        let (a0, l2b) = match expr.srcs.first()? {
            Operand::L2bm {
                addr,
                l2b: Some(l2b),
            } => (*addr, *l2b),
            _ => return None,
        };
        if l2b >= 2 {
            return None;
        }
        let a1 = match expr.dsts.first()? {
            Operand::Dar { addr } if (*addr as usize) < crate::blocks::DAR_ENTRIES => *addr,
            _ => return None,
        };
        return Some(L2Line {
            op: 5,
            a0,
            a1,
            l1b: 0,
            mask: 0xff,
            l2b,
            cycles: 0xf,
        });
    }
    if *op == L2Op::Darw {
        if !expr.srcs.is_empty() || !expr.dsts.is_empty() {
            return None;
        }
        return Some(L2Line {
            op: 6,
            a0: 0,
            a1: 0,
            l1b: 0,
            mask: 0xff,
            l2b: 0,
            cycles: 0xf,
        });
    }
    let a0 = addr_of(expr.srcs.first()?)?;
    let a1 = addr_of(expr.dsts.first()?)?;
    match op {
        L2Op::Distrib { set } => Some(L2Line {
            op: 0,
            a0,
            a1,
            l1b: 0,
            mask: set.mask,
            l2b: 0,
            cycles: 0xf,
        }),
        L2Op::Bcast { set } => Some(L2Line {
            op: 1,
            a0,
            a1,
            l1b: 0,
            mask: set.mask,
            l2b: 0,
            cycles: 0xf,
        }),
        L2Op::Bcast2 { set } => Some(L2Line {
            op: 3,
            a0,
            a1,
            l1b: 0,
            mask: set.mask,
            l2b: 0,
            cycles: 0xf,
        }),
        L2Op::Gather => Some(L2Line {
            op: 4,
            a0,
            a1,
            l1b: 0,
            mask: 0xff,
            l2b: 0,
            cycles: 0xf,
        }),
        L2Op::FromL1b { l1b } => Some(L2Line {
            op: 2,
            a0,
            a1,
            l1b: *l1b,
            mask: 0xff,
            l2b: 0,
            cycles: 0xf,
        }),
        _ => None,
    }
}

/// An L2BM reduction or internal multicast: op 0 Reduce, 1 Reduce2, 2 Imcast.
#[derive(Clone, Copy, Debug)]
pub struct L2RedLine {
    pub op: u8,
    pub a0: u32,
    pub a1: u32,
    /// L1B set mask and immode (unused by Reduce2).
    pub mask: u8,
    pub immode: u8,
    /// Element width in bits (unused by Imcast).
    pub bits: u32,
    /// Reduction kind: 0 fadd, 1 max, 2 min, 3 iadd, 4 band, 5 and, 6 bor, 7 or.
    pub rrn: u8,
    /// Cycles of an Imcast to run (see `L2Line::cycles`). Other ops run every cycle.
    pub cycles: u8,
}

fn mv_rrn_code(rrn: Rrn) -> u8 {
    match rrn.op {
        RrnOp::Fadd => 0,
        RrnOp::Max => 1,
        RrnOp::Min => 2,
        RrnOp::Iadd => 3,
        RrnOp::Band => 4,
        RrnOp::And => 5,
        RrnOp::Bor => 6,
        RrnOp::Or => 7,
    }
}

pub fn l2_reduce_line_from_expr(expr: &Expr) -> Option<L2RedLine> {
    let Op::L2(op) = &expr.op else {
        return None;
    };
    let addr_of = |op: &Operand| -> Option<u32> {
        match op {
            Operand::L2bm { addr, l2b: None } => Some(*addr),
            // `$lbi` is L1BM address 0 here (CPU: Blocks::l2).
            Operand::L1bm { addr, .. } => Some(addr.unwrap_or(0)),
            _ => None,
        }
    };
    let a0 = addr_of(expr.srcs.first()?)?;
    let a1 = addr_of(expr.dsts.first()?)?;
    match op {
        L2Op::Reduce { rrn, set } => Some(L2RedLine {
            op: 0,
            a0,
            a1,
            mask: set.mask,
            immode: set.immode,
            bits: rrn.bits(),
            rrn: mv_rrn_code(*rrn),
            cycles: 0xf,
        }),
        L2Op::Reduce2 { rrn } => Some(L2RedLine {
            op: 1,
            a0,
            a1,
            mask: 0xff,
            immode: 0,
            bits: rrn.bits(),
            rrn: mv_rrn_code(*rrn),
            cycles: 0xf,
        }),
        L2Op::Imcast { set } => Some(L2RedLine {
            op: 2,
            a0,
            a1,
            mask: set.mask,
            immode: set.immode,
            bits: 0,
            rrn: 0,
            cycles: 0xf,
        }),
        _ => None,
    }
}

/// A matrix-register write (`dmwrite`/`fmwrite`/`gmwrite`/`hmwrite`).
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct MatWriteLine {
    /// Precision code shared with the kernel: 0 D, 1 F, 2 G, 3 H.
    pub prec: u32,
    pub side: u32,
    /// Access length of the matrix-register destination (2 or 4 words).
    pub wl: u32,
    pub addr: u32,
    pub src: AluSrc,
}

/// A matrix-register read (`dmread`/`fmread`/`gmread`/`hmread`).
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct MatReadLine {
    pub prec: u32,
    pub side: u32,
    pub addr: u32,
    pub ndst: u32,
    pub dst: [AluDstDesc; 16],
    pub flush_kind: u32,
    pub flush_entry: u32,
    pub flush_pattern: u32,
    pub flush_ll: u32,
}

/// A matrix MAU line (`dmfma`/`fmmul`/`gmfma`/`hmfma` and friends).
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct MatMauLine {
    pub prec: u32,
    pub side: u32,
    /// 0 FMA, 1 MUL, 2 ADD, 3 PASSA. Only FMA reads the y operand.
    pub kind: u32,
    /// 0 none, 1 upper two rows, 2 lower rows (SDM 3.6.9.2).
    pub half: u32,
    pub round: u32,
    pub x: AluSrc,
    pub y: AluSrc,
    pub ndst: u32,
    pub dst: [AluDstDesc; 16],
    pub flush_kind: u32,
    pub flush_entry: u32,
    pub flush_pattern: u32,
    pub flush_ll: u32,
}

/// Precision-dependent formats of one matrix operand set.
struct MatFormats {
    x: crate::float::Fmt,
    nx: usize,
    y: crate::float::Fmt,
    ny: usize,
}

fn mat_formats(prec: Prec) -> MatFormats {
    match prec {
        Prec::D => MatFormats { x: DOUBLE, nx: 1, y: DOUBLE, ny: 1 },
        Prec::F => MatFormats { x: SINGLE, nx: 1, y: SINGLE, ny: 2 },
        Prec::G => MatFormats { x: SINGLE, nx: 2, y: SINGLE, ny: 2 },
        Prec::H => MatFormats { x: HALF, nx: 4, y: SINGLE, ny: 4 },
        _ => unreachable!(),
    }
}

fn mat_prec(prec: &Prec) -> Option<Prec> {
    matches!(prec, Prec::D | Prec::F | Prec::G | Prec::H).then_some(*prec)
}

fn mat_dsts(expr: &Expr, mask_state: MaskState) -> Option<([AluDstDesc; 16], u32)> {
    if expr.dsts.is_empty() || expr.dsts.len() > 16 {
        return None;
    }
    let single_line = expr.dsts.iter().any(has_explicit_mask);
    let mut dst = [AluDstDesc::default(); 16];
    for (i, operand) in expr.dsts.iter().enumerate() {
        dst[i] = alu_dst_desc(operand, mask_state, single_line)?;
    }
    Some((dst, expr.dsts.len() as u32))
}

fn mat_flush(expr: &Expr) -> (u32, u32, u32, u32) {
    alu_flush(expr)
}

/// Whether a matrix source operand's `e`/`r` option fits one bus for `n` elements.
fn mat_source(op: &Operand, f: crate::float::Fmt, n: usize) -> Option<AluSrc> {
    let src = alu_source(op)?;
    if src.fixed != 0 || !source_options_fit(src, f, n) {
        return None;
    }
    Some(src)
}

/// Builds a `MatWriteLine` for a matrix-register write of any documented precision.
pub fn mat_write_line_from_expr(expr: &Expr) -> Option<MatWriteLine> {
    let Op::MatWrite { prec } = &expr.op else {
        return None;
    };
    let prec = mat_prec(prec)?;
    if expr.srcs.len() != 1 || expr.dsts.is_empty() {
        return None;
    }
    let Operand::Mat {
        y,
        wl,
        row: Some(addr),
    } = &expr.dsts[0]
    else {
        return None;
    };
    let f = match prec {
        Prec::D => DOUBLE,
        Prec::H => HALF,
        _ => SINGLE,
    };
    // A two-row half write reads eight halves per PE, or four rounded from singles.
    let rounded = matches!(expr.srcs[0], Operand::Mem { rnd: true, .. } | Operand::Forward { rnd: true, .. });
    let per_pe = match prec {
        Prec::D => 1,
        Prec::H if *wl == 4 && !rounded => 8,
        Prec::H => 4,
        _ => 2,
    };
    let src = mat_source(&expr.srcs[0], f, per_pe)?;
    Some(MatWriteLine {
        prec: alu_prec_code(Some(prec)),
        side: *y as u32,
        wl: *wl as u32,
        addr: *addr,
        src,
    })
}

/// Builds a `MatReadLine` for a matrix-register read of any documented precision.
pub fn mat_read_line_from_expr(expr: &Expr, mask_state: MaskState) -> Option<MatReadLine> {
    let Op::MatRead { prec } = &expr.op else {
        return None;
    };
    let prec = mat_prec(prec)?;
    if expr.srcs.len() != 1 {
        return None;
    }
    let Operand::Mat {
        y,
        row: Some(addr),
        ..
    } = &expr.srcs[0]
    else {
        return None;
    };
    let (dst, ndst) = mat_dsts(expr, mask_state)?;
    let (flush_kind, flush_entry, flush_pattern, flush_ll) = mat_flush(expr);
    Some(MatReadLine {
        prec: alu_prec_code(Some(prec)),
        side: *y as u32,
        addr: *addr,
        ndst,
        dst,
        flush_kind,
        flush_entry,
        flush_pattern,
        flush_ll,
    })
}

/// Builds a `MatMauLine` for a matrix MAU expression of any documented precision,
/// including the `(u|d)` row selection, output rounding, masks and flush.
pub fn mat_mau_line_from_expr(expr: &Expr, mask_state: MaskState) -> Option<MatMauLine> {
    let Op::Mau {
        prec,
        matrix: true,
        kind,
        half,
        round,
    } = &expr.op
    else {
        return None;
    };
    let prec = mat_prec(prec)?;
    let formats = mat_formats(prec);
    let kind_code = match kind {
        MauKind::Fma => 0u32,
        MauKind::Mul => 1,
        MauKind::Add => 2,
        MauKind::Passa => 3,
    };
    let half_code = match half {
        None => 0,
        Some('u') => 1,
        Some('d') => 2,
        _ => return None,
    };
    let want = if kind_code == 0 { 3 } else { 2 };
    if expr.srcs.len() != want {
        return None;
    }
    let Operand::Mat {
        y: side_y,
        row: None,
        ..
    } = &expr.srcs[0]
    else {
        return None;
    };
    let x = mat_source(&expr.srcs[1], formats.x, formats.nx)?;
    // The emulator stops on a pseudo-single product of an extended x. The CPU poisons the
    // result and fails when it is used; the GPU has no deferred errors, so it rejects the line.
    if prec == Prec::G && x.ext != 0 {
        return None;
    }
    let y = if kind_code == 0 {
        mat_source(&expr.srcs[2], formats.y, formats.ny)?
    } else {
        AluSrc::default()
    };
    let (dst, ndst) = mat_dsts(expr, mask_state)?;
    let (flush_kind, flush_entry, flush_pattern, flush_ll) = mat_flush(expr);
    Some(MatMauLine {
        prec: alu_prec_code(Some(prec)),
        side: *side_y as u32,
        kind: kind_code,
        half: half_code,
        round: *round as u32,
        x,
        y,
        ndst,
        dst,
        flush_kind,
        flush_entry,
        flush_pattern,
        flush_ll,
    })
}

/// LM0, LM1, GRF0 and GRF1 in device memory, in the same PE-major layout as
/// `machine::Mem`.
pub struct GpuState {
    lm0: u64,
    lm1: u64,
    grf0: u64,
    grf1: u64,
    mauf: u64,
    aluf: u64,
    mask: u64,
    t: u64,
    l1bm: u64,
    l2bm: u64,
    /// L1BM turnaround registers ($lbi): L1BS x 4 cycles x 64 long words.
    lbi: u64,
    /// Snapshot of $lbi taken at the start of a step.
    lbi_snap: u64,
    /// PDM (4 x `mv::PDM_LONGS`) and a truncated DRAM (4 x `dram_longs`).
    /// Both are zero when the state was allocated without MV support.
    pdm: u64,
    dram: u64,
    scratch: u64,
    dram_longs: u64,
    scratch_longs: u64,
    /// 1,024 MABs x 2 faces x 16 physical rows x 8 words.
    mats: u64,
    /// Matrix read forwarding register, 4 cycles x 4 words per PE.
    mreadf: u64,
    /// L1BM-to-PE forwarding register, 4 cycles x 4 words per PE.
    lbf: u64,
    /// Base address registers (`$mb`/`$nb`), one word per PE.
    bar0: u64,
    bar1: u64,
    /// DAR and DAR buffer of the four groups, and the two address counters.
    dar: u64,
    darbuf: u64,
    dar_addr: u64,
    /// Count of indirect MV accesses outside the device DRAM (checked by the driver).
    mv_errors: u64,
    free: CuMemFree,
}

impl Drop for GpuState {
    fn drop(&mut self) {
        unsafe {
            for pointer in [
                self.lm0,
                self.lm1,
                self.grf0,
                self.grf1,
                self.mauf,
                self.aluf,
                self.mask,
                self.t,
                self.l1bm,
                self.l2bm,
                self.lbi,
                self.lbi_snap,
                self.pdm,
                self.dram,
                self.scratch,
                self.mats,
                self.mreadf,
                self.lbf,
                self.bar0,
                self.bar1,
                self.dar,
                self.darbuf,
                self.dar_addr,
                self.mv_errors,
            ] {
                if pointer != 0 {
                    (self.free)(pointer);
                }
            }
        }
    }
}

pub struct Gpu {
    _cuda: Library,
    _nvrtc: Library,
    context: CuContext,
    stream: CuStream,
    function: CuFunction,
    mau_function: CuFunction,
    alu_function: CuFunction,
    bfn_function: CuFunction,
    l1_function: CuFunction,
    l1_write_function: CuFunction,
    l2_function: CuFunction,
    l2_reduce_function: CuFunction,
    mv_function: CuFunction,
    mat_write_function: CuFunction,
    mat_read_function: CuFunction,
    mat_mau_function: CuFunction,
    zero_mreadf_function: CuFunction,
    transpose_function: CuFunction,
    program_function: CuFunction,
    copy_rows_function: CuFunction,
    cu_launch_coop: CuLaunchCooperativeKernel,
    cu_func_attr: CuFuncGetAttribute,
    cu_module_load: CuModuleLoad,
    cu_module_get_global: CuModuleGetGlobal,
    cu_get_function: CuModuleGetFunction,
    nvrtc_create: NvrtcCreate,
    nvrtc_compile: NvrtcCompile,
    nvrtc_log_size: NvrtcGetSize,
    nvrtc_log: NvrtcGet,
    nvrtc_cubin_size: NvrtcGetSize,
    nvrtc_cubin: NvrtcGet,
    nvrtc_destroy: NvrtcDestroy,
    /// Compute capability (major, minor) of the device.
    arch: (i32, i32),
    /// Device staging buffer for the PE-major <-> address-major transposes.
    stage: u64,
    cu_ctx_destroy: CuCtxDestroy,
    cu_mem_alloc: CuMemAlloc,
    cu_mem_free: CuMemFree,
    cu_htod: CuMemcpyHtoD,
    cu_dtoh: CuMemcpyDtoH,
    cu_dtod: CuMemcpyDtoD,
    cu_dtod_async: CuMemcpyDtoDAsync,
    cu_launch: CuLaunchKernel,
    cu_sync: CuCtxSync,
    cu_stream_create: CuStreamCreate,
    cu_stream_destroy: CuStreamDestroy,
    cu_begin_capture: CuStreamBeginCapture,
    cu_end_capture: CuStreamEndCapture,
    cu_instantiate: CuGraphInstantiateWithFlags,
    cu_graph_launch: CuGraphLaunch,
    cu_graph_exec_destroy: CuGraphExecDestroy,
    cu_graph_destroy: CuGraphDestroy,
    cu_error: CuGetErrorString,
    cu_event_create: CuEventCreate,
    cu_event_record: CuEventRecord,
    cu_event_record_flags: CuEventRecordWithFlags,
    cu_event_sync: CuEventSynchronize,
    cu_event_elapsed: CuEventElapsedTime,
    /// Set between `begin_capture` and `end_capture`. A context sync is illegal
    /// while a stream is capturing, so `sync` becomes a no-op for that window.
    capturing: Cell<bool>,
}

unsafe impl Send for Gpu {}

impl Gpu {
    /// Initializes the first GPU and compiles the vfma kernel.
    pub fn new() -> Result<Gpu, String> {
        let cuda = unsafe { Library::new("libcuda.so.1") }
            .map_err(|e| format!("libcuda.so.1: {e}"))?;
        let nvrtc = load_nvrtc()?;

        let cu_init: CuInit = load!(cuda, b"cuInit\0", CuInit);
        let cu_device_get: CuDeviceGet = load!(cuda, b"cuDeviceGet\0", CuDeviceGet);
        let cu_attr: CuDeviceGetAttribute =
            load!(cuda, b"cuDeviceGetAttribute\0", CuDeviceGetAttribute);
        let cu_ctx_create: CuCtxCreate = load!(cuda, b"cuCtxCreate_v2\0", CuCtxCreate);
        let cu_ctx_destroy: CuCtxDestroy = load!(cuda, b"cuCtxDestroy_v2\0", CuCtxDestroy);
        let cu_module_load: CuModuleLoad =
            load!(cuda, b"cuModuleLoadDataEx\0", CuModuleLoad);
        let cu_get_function: CuModuleGetFunction =
            load!(cuda, b"cuModuleGetFunction\0", CuModuleGetFunction);
        let cu_mem_alloc: CuMemAlloc = load!(cuda, b"cuMemAlloc_v2\0", CuMemAlloc);
        let cu_mem_free: CuMemFree = load!(cuda, b"cuMemFree_v2\0", CuMemFree);
        let cu_htod: CuMemcpyHtoD = load!(cuda, b"cuMemcpyHtoD_v2\0", CuMemcpyHtoD);
        let cu_dtoh: CuMemcpyDtoH = load!(cuda, b"cuMemcpyDtoH_v2\0", CuMemcpyDtoH);
        let cu_dtod: CuMemcpyDtoD = load!(cuda, b"cuMemcpyDtoD_v2\0", CuMemcpyDtoD);
        let cu_dtod_async: CuMemcpyDtoDAsync =
            load!(cuda, b"cuMemcpyDtoDAsync_v2\0", CuMemcpyDtoDAsync);
        let cu_launch: CuLaunchKernel = load!(cuda, b"cuLaunchKernel\0", CuLaunchKernel);
        let cu_launch_coop: CuLaunchCooperativeKernel =
            load!(cuda, b"cuLaunchCooperativeKernel\0", CuLaunchCooperativeKernel);
        let cu_module_get_global: CuModuleGetGlobal =
            load!(cuda, b"cuModuleGetGlobal_v2\0", CuModuleGetGlobal);
        let cu_func_attr: CuFuncGetAttribute =
            load!(cuda, b"cuFuncGetAttribute\0", CuFuncGetAttribute);
        let cu_sync: CuCtxSync = load!(cuda, b"cuCtxSynchronize\0", CuCtxSync);
        let cu_stream_create: CuStreamCreate =
            load!(cuda, b"cuStreamCreate\0", CuStreamCreate);
        let cu_stream_destroy: CuStreamDestroy =
            load!(cuda, b"cuStreamDestroy_v2\0", CuStreamDestroy);
        let cu_begin_capture: CuStreamBeginCapture =
            load!(cuda, b"cuStreamBeginCapture\0", CuStreamBeginCapture);
        let cu_end_capture: CuStreamEndCapture =
            load!(cuda, b"cuStreamEndCapture\0", CuStreamEndCapture);
        let cu_instantiate: CuGraphInstantiateWithFlags =
            load!(cuda, b"cuGraphInstantiateWithFlags\0", CuGraphInstantiateWithFlags);
        let cu_graph_launch: CuGraphLaunch =
            load!(cuda, b"cuGraphLaunch\0", CuGraphLaunch);
        let cu_graph_exec_destroy: CuGraphExecDestroy =
            load!(cuda, b"cuGraphExecDestroy\0", CuGraphExecDestroy);
        let cu_graph_destroy: CuGraphDestroy =
            load!(cuda, b"cuGraphDestroy\0", CuGraphDestroy);
        let cu_error: CuGetErrorString = load!(cuda, b"cuGetErrorString\0", CuGetErrorString);
        let cu_event_create: CuEventCreate = load!(cuda, b"cuEventCreate\0", CuEventCreate);
        let cu_event_record: CuEventRecord = load!(cuda, b"cuEventRecord\0", CuEventRecord);
        let cu_event_record_flags: CuEventRecordWithFlags =
            load!(cuda, b"cuEventRecordWithFlags\0", CuEventRecordWithFlags);
        let cu_event_sync: CuEventSynchronize =
            load!(cuda, b"cuEventSynchronize\0", CuEventSynchronize);
        let cu_event_elapsed: CuEventElapsedTime =
            load!(cuda, b"cuEventElapsedTime_v2\0", CuEventElapsedTime);

        let nvrtc_create: NvrtcCreate = load!(nvrtc, b"nvrtcCreateProgram\0", NvrtcCreate);
        let nvrtc_compile: NvrtcCompile = load!(nvrtc, b"nvrtcCompileProgram\0", NvrtcCompile);
        let nvrtc_log_size: NvrtcGetSize = load!(nvrtc, b"nvrtcGetProgramLogSize\0", NvrtcGetSize);
        let nvrtc_log: NvrtcGet = load!(nvrtc, b"nvrtcGetProgramLog\0", NvrtcGet);
        let nvrtc_ptx_size: NvrtcGetSize = load!(nvrtc, b"nvrtcGetPTXSize\0", NvrtcGetSize);
        let nvrtc_ptx: NvrtcGet = load!(nvrtc, b"nvrtcGetPTX\0", NvrtcGet);
        let nvrtc_destroy: NvrtcDestroy = load!(nvrtc, b"nvrtcDestroyProgram\0", NvrtcDestroy);
        let nvrtc_cubin_size: NvrtcGetSize = load!(nvrtc, b"nvrtcGetCUBINSize\0", NvrtcGetSize);
        let nvrtc_cubin: NvrtcGet = load!(nvrtc, b"nvrtcGetCUBIN\0", NvrtcGet);

        let check = |code: CuResult, what: &str| -> Result<(), String> {
            if code == 0 {
                return Ok(());
            }
            let mut text: *const c_char = std::ptr::null();
            unsafe { cu_error(code, &mut text) };
            let message = if text.is_null() {
                format!("error {code}")
            } else {
                unsafe { CStr::from_ptr(text) }
                    .to_string_lossy()
                    .into_owned()
            };
            Err(format!("{what}: {message}"))
        };

        unsafe { cu_init(0) };
        let mut device: CuDevice = 0;
        check(unsafe { cu_device_get(&mut device, 0) }, "cuDeviceGet")?;
        let mut major: c_int = 0;
        let mut minor: c_int = 0;
        let _ = unsafe { cu_attr(&mut major, 75, device) };
        let _ = unsafe { cu_attr(&mut minor, 76, device) };
        if major == 0 {
            major = 8;
            minor = 6;
        }
        let mut context: CuContext = std::ptr::null_mut();
        check(unsafe { cu_ctx_create(&mut context, 0, device) }, "cuCtxCreate")?;

        // The MV kernel reuses the Fmt/round_pack helpers of the vfma kernel,
        // so both files are compiled as one translation unit.
        let source = concat!(
            include_str!("../gpu/vfma_kernel.cu"),
            include_str!("../gpu/mv_kernel.cu"),
            include_str!("../gpu/program_kernel.cu")
        );
        let source_c = CString::new(source).map_err(|e| e.to_string())?;
        let name = CString::new("vfma.cu").unwrap();
        let mut program: NvrtcProgram = std::ptr::null_mut();
        let created = unsafe {
            nvrtc_create(
                &mut program,
                source_c.as_ptr(),
                name.as_ptr(),
                0,
                std::ptr::null(),
                std::ptr::null(),
            )
        };
        if created != 0 {
            check(unsafe { cu_ctx_destroy(context) }, "cuCtxDestroy")?;
            return Err(format!("nvrtcCreateProgram: {created}"));
        }
        let arch = CString::new(format!("--gpu-architecture=compute_{major}{minor}")).unwrap();
        let int128 = CString::new("--device-int128").unwrap();
        // Extra NVRTC options for experiments, e.g. MNCORE_NVRTC_OPTS="-DFOO".
        let extra: Vec<CString> = std::env::var("MNCORE_NVRTC_OPTS")
            .unwrap_or_default()
            .split_whitespace()
            .map(|o| CString::new(o).unwrap())
            .collect();
        let mut options = vec![arch.as_ptr(), int128.as_ptr()];
        options.extend(extra.iter().map(|o| o.as_ptr()));
        let compiled = unsafe { nvrtc_compile(program, options.len() as c_int, options.as_ptr()) };
        if compiled != 0 {
            let mut size = 0usize;
            unsafe { nvrtc_log_size(program, &mut size) };
            let mut log = vec![0u8; size.max(1)];
            if size > 0 {
                unsafe { nvrtc_log(program, log.as_mut_ptr() as *mut c_char) };
            }
            unsafe { nvrtc_destroy(&mut program) };
            unsafe { cu_ctx_destroy(context) };
            return Err(format!(
                "nvrtcCompileProgram: {}",
                String::from_utf8_lossy(&log)
            ));
        }
        let mut ptx_size = 0usize;
        unsafe { nvrtc_ptx_size(program, &mut ptx_size) };
        let mut ptx = vec![0u8; ptx_size];
        unsafe { nvrtc_ptx(program, ptx.as_mut_ptr() as *mut c_char) };
        unsafe { nvrtc_destroy(&mut program) };
        if let Ok(path) = std::env::var("MNCORE_DUMP_PTX") {
            let _ = std::fs::write(path, &ptx[..ptx.len().saturating_sub(1)]);
        }

        let mut module: CuModule = std::ptr::null_mut();
        check(
            unsafe {
                cu_module_load(
                    &mut module,
                    ptx.as_ptr() as *const c_void,
                    0,
                    std::ptr::null(),
                    std::ptr::null(),
                )
            },
            "cuModuleLoadDataEx",
        )?;
        let mut function: CuFunction = std::ptr::null_mut();
        check(
            unsafe { cu_get_function(&mut function, module, b"vfma_f32\0".as_ptr() as *const c_char) },
            "cuModuleGetFunction",
        )?;
        let mut mau_function: CuFunction = std::ptr::null_mut();
        check(
            unsafe { cu_get_function(&mut mau_function, module, b"mau_line\0".as_ptr() as *const c_char) },
            "cuModuleGetFunction(mau_line)",
        )?;
        let mut alu_function: CuFunction = std::ptr::null_mut();
        check(
            unsafe { cu_get_function(&mut alu_function, module, b"alu_line\0".as_ptr() as *const c_char) },
            "cuModuleGetFunction(alu_line)",
        )?;
        let mut bfn_function: CuFunction = std::ptr::null_mut();
        check(
            unsafe { cu_get_function(&mut bfn_function, module, b"bfn_line\0".as_ptr() as *const c_char) },
            "cuModuleGetFunction(bfn_line)",
        )?;
        let mut l1_function: CuFunction = std::ptr::null_mut();
        check(
            unsafe { cu_get_function(&mut l1_function, module, b"l1_read_line\0".as_ptr() as *const c_char) },
            "cuModuleGetFunction(l1_read_line)",
        )?;
        let mut l1_write_function: CuFunction = std::ptr::null_mut();
        check(
            unsafe { cu_get_function(&mut l1_write_function, module, b"l1_write_line\0".as_ptr() as *const c_char) },
            "cuModuleGetFunction(l1_write_line)",
        )?;
        let mut l2_function: CuFunction = std::ptr::null_mut();
        check(
            unsafe { cu_get_function(&mut l2_function, module, b"l2_line\0".as_ptr() as *const c_char) },
            "cuModuleGetFunction(l2_line)",
        )?;
        let mut l2_reduce_function: CuFunction = std::ptr::null_mut();
        check(
            unsafe {
                cu_get_function(
                    &mut l2_reduce_function,
                    module,
                    b"l2_reduce_line\0".as_ptr() as *const c_char,
                )
            },
            "cuModuleGetFunction(l2_reduce_line)",
        )?;
        let mut mv_function: CuFunction = std::ptr::null_mut();
        check(
            unsafe { cu_get_function(&mut mv_function, module, b"mv_line\0".as_ptr() as *const c_char) },
            "cuModuleGetFunction(mv_line)",
        )?;
        let mut mat_write_function: CuFunction = std::ptr::null_mut();
        check(
            unsafe {
                cu_get_function(
                    &mut mat_write_function,
                    module,
                    b"mat_write_line\0".as_ptr() as *const c_char,
                )
            },
            "cuModuleGetFunction(mat_write_line)",
        )?;
        let mut mat_read_function: CuFunction = std::ptr::null_mut();
        check(
            unsafe {
                cu_get_function(
                    &mut mat_read_function,
                    module,
                    b"mat_read_line\0".as_ptr() as *const c_char,
                )
            },
            "cuModuleGetFunction(mat_read_line)",
        )?;
        let mut mat_mau_function: CuFunction = std::ptr::null_mut();
        check(
            unsafe {
                cu_get_function(
                    &mut mat_mau_function,
                    module,
                    b"mat_mau_line\0".as_ptr() as *const c_char,
                )
            },
            "cuModuleGetFunction(mat_mau_line)",
        )?;
        let mut zero_mreadf_function: CuFunction = std::ptr::null_mut();
        check(
            unsafe {
                cu_get_function(
                    &mut zero_mreadf_function,
                    module,
                    b"zero_mreadf\0".as_ptr() as *const c_char,
                )
            },
            "cuModuleGetFunction(zero_mreadf)",
        )?;
        let mut transpose_function: CuFunction = std::ptr::null_mut();
        check(
            unsafe {
                cu_get_function(
                    &mut transpose_function,
                    module,
                    b"pe_transpose\0".as_ptr() as *const c_char,
                )
            },
            "cuModuleGetFunction(pe_transpose)",
        )?;
        let mut program_function: CuFunction = std::ptr::null_mut();
        check(
            unsafe {
                cu_get_function(
                    &mut program_function,
                    module,
                    b"run_program\0".as_ptr() as *const c_char,
                )
            },
            "cuModuleGetFunction(run_program)",
        )?;
        let mut copy_rows_function: CuFunction = std::ptr::null_mut();
        check(
            unsafe {
                cu_get_function(&mut copy_rows_function, module, b"copy_rows_u64\0".as_ptr() as *const c_char)
            },
            "cuModuleGetFunction(copy_rows_u64)",
        )?;
        // The emulator's rounding table of half products with extended factors.
        let mut table_ptr: u64 = 0;
        let mut table_size: usize = 0;
        check(
            unsafe {
                cu_module_get_global(
                    &mut table_ptr,
                    &mut table_size,
                    module,
                    b"hm_ext_round\0".as_ptr() as *const c_char,
                )
            },
            "cuModuleGetGlobal(hm_ext_round)",
        )?;
        let table = crate::float::HMUL_EXT_ROUND;
        if table_size != table.len() {
            return Err(format!("hm_ext_round has {table_size} bytes"));
        }
        check(
            unsafe { cu_htod(table_ptr, table.as_ptr() as *const c_void, table.len()) },
            "upload hm_ext_round",
        )?;
        check(unsafe { cu_sync() }, "sync hm_ext_round")?;
        let mut stage: u64 = 0;
        check(
            unsafe {
                cu_mem_alloc(&mut stage, crate::machine::PES * crate::machine::LM_WORDS * 4)
            },
            "cuMemAlloc(stage)",
        )?;
        let mut stream: CuStream = std::ptr::null_mut();
        check(
            unsafe { cu_stream_create(&mut stream, 1) },
            "cuStreamCreate",
        )?;
        Ok(Gpu {
            _cuda: cuda,
            _nvrtc: nvrtc,
            context,
            stream,
            function,
            mau_function,
            alu_function,
            bfn_function,
            l1_function,
            l1_write_function,
            l2_function,
            l2_reduce_function,
            mv_function,
            mat_write_function,
            mat_read_function,
            mat_mau_function,
            zero_mreadf_function,
            transpose_function,
            program_function,
            copy_rows_function,
            cu_launch_coop,
            cu_func_attr,
            cu_module_load,
            cu_module_get_global,
            cu_get_function,
            nvrtc_create,
            nvrtc_compile,
            nvrtc_log_size,
            nvrtc_log,
            nvrtc_cubin_size,
            nvrtc_cubin,
            nvrtc_destroy,
            arch: (major, minor),
            stage,
            cu_ctx_destroy,
            cu_mem_alloc,
            cu_mem_free,
            cu_htod,
            cu_dtoh,
            cu_dtod,
            cu_dtod_async,
            cu_launch,
            cu_sync,
            cu_stream_create,
            cu_stream_destroy,
            cu_begin_capture,
            cu_end_capture,
            cu_instantiate,
            cu_graph_launch,
            cu_graph_exec_destroy,
            cu_graph_destroy,
            cu_error,
            cu_event_create,
            cu_event_record,
            cu_event_record_flags,
            cu_event_sync,
            cu_event_elapsed,
            capturing: Cell::new(false),
        })
    }

    fn error(&self, code: CuResult) -> String {
        let mut text: *const c_char = std::ptr::null();
        unsafe { (self.cu_error)(code, &mut text) };
        if text.is_null() {
            format!("error {code}")
        } else {
            unsafe { CStr::from_ptr(text) }
                .to_string_lossy()
                .into_owned()
        }
    }

    fn check(&self, code: CuResult, what: &str) -> Result<(), String> {
        if code == 0 {
            Ok(())
        } else {
            Err(format!("{what}: {}", self.error(code)))
        }
    }

    /// Uploads per-PE state given PE-major (`[pe][word]`, the CPU layout) into
    /// the device's address-major layout (`[word][pe]`).
    fn htod_pe(&self, pointer: u64, words: &[u32], width: usize, what: &str) -> Result<(), String> {
        if words.len() != crate::machine::PES * width {
            return Err(format!("{what}: slice has the wrong length"));
        }
        self.check(
            unsafe { (self.cu_htod)(self.stage, words.as_ptr() as *const c_void, words.len() * 4) },
            what,
        )?;
        // A pageable upload may return before its DMA lands, and the transpose
        // runs on a non-blocking stream, so wait for the copy first.
        self.check(unsafe { (self.cu_sync)() }, what)?;
        self.transpose_pe(self.stage, pointer, width, 0, what)
    }

    /// Downloads per-PE state from the device's address-major layout into
    /// PE-major order.
    fn dtoh_pe(&self, pointer: u64, out: &mut [u32], width: usize, what: &str) -> Result<(), String> {
        if out.len() != crate::machine::PES * width {
            return Err(format!("{what}: slice has the wrong length"));
        }
        self.transpose_pe(pointer, self.stage, width, 1, what)?;
        self.check(
            unsafe { (self.cu_dtoh)(out.as_mut_ptr() as *mut c_void, self.stage, out.len() * 4) },
            what,
        )
    }

    /// `dir` 0: PE-major `src` to address-major `dst`; 1: the reverse.
    fn transpose_pe(&self, src: u64, dst: u64, width: usize, dir: i32, what: &str) -> Result<(), String> {
        let mut src = src;
        let mut dst = dst;
        let mut width_arg = width as i32;
        let mut dir = dir;
        let mut args = [
            &mut src as *mut u64 as *mut c_void,
            &mut dst as *mut u64 as *mut c_void,
            &mut width_arg as *mut i32 as *mut c_void,
            &mut dir as *mut i32 as *mut c_void,
        ];
        let total = (crate::machine::PES * width) as u32;
        self.check(
            unsafe {
                (self.cu_launch)(
                    self.transpose_function,
                    total.div_ceil(256),
                    1,
                    1,
                    256,
                    1,
                    1,
                    0,
                    self.stream,
                    args.as_mut_ptr(),
                    std::ptr::null_mut(),
                )
            },
            what,
        )?;
        self.check(unsafe { (self.cu_sync)() }, what)
    }

    /// Allocates the four PE memories and the L1BM/L2BM buffers on the device.
    pub fn allocate_state(&self) -> Result<GpuState, String> {
        self.allocate_state_with_mv(0, 0)
    }

    /// Allocates the base state plus PDM and MV support.
    ///
    /// The full CPU DRAM is 4 x 512 Mi long words (128 GiB), so the device keeps
    /// only `dram_longs` long words per group. MV statements whose DRAM access
    /// bound (`addr + size`) exceeds this capacity are rejected by
    /// `run_mv_line`; `MvLine::dram_longs_needed` gives a fitting size.
    /// `scratch_longs` is used by the two-pass snapshot of overlapping `mvp`.
    pub fn allocate_state_with_mv(
        &self,
        dram_longs: u64,
        scratch_longs: u64,
    ) -> Result<GpuState, String> {
        let lm_bytes = crate::machine::PES * crate::machine::LM_WORDS * 4;
        let grf_bytes = crate::machine::PES * crate::machine::GRF_WORDS * 4;
        let fwd_bytes = crate::machine::PES * 16 * 4;
        let l1bm_bytes = crate::blocks::L1BS * crate::blocks::L1BM_LONGS * 8;
        let l2bm_bytes = crate::blocks::L2BS * crate::blocks::L2BM_LONGS * 8;
        let lbi_bytes = crate::blocks::L1BS * 4 * 128 * 8;
        let mats_bytes = MAT_WORDS * 4;
        let bar_bytes = crate::machine::PES * 4;
        let dar_bytes = crate::mv::GROUPS * crate::blocks::DAR_ENTRIES * 4;
        let darbuf_bytes = crate::mv::GROUPS * crate::blocks::DARBUF_ENTRIES * 4;
        let dar_addr_bytes = 2 * 4;
        let mv_error_bytes = 4;
        let mut sizes = vec![
            lm_bytes,
            lm_bytes,
            grf_bytes,
            grf_bytes,
            fwd_bytes,
            fwd_bytes,
            fwd_bytes,
            fwd_bytes,
            l1bm_bytes,
            l2bm_bytes,
            lbi_bytes,
            mats_bytes,
            fwd_bytes,
            bar_bytes,
            bar_bytes,
            dar_bytes,
            darbuf_bytes,
            dar_addr_bytes,
            mv_error_bytes,
            fwd_bytes,
        ];
        let want_mv = dram_longs > 0;
        if want_mv {
            let pdm_bytes = (crate::mv::GROUPS as u64 * crate::mv::PDM_LONGS * 8) as usize;
            let dram_bytes = usize::try_from(dram_longs)
                .ok()
                .and_then(|n| n.checked_mul(crate::mv::GROUPS).and_then(|n| n.checked_mul(8)))
                .ok_or("MV DRAM size overflows usize")?;
            let scratch_bytes = usize::try_from(scratch_longs.max(1))
                .ok()
                .and_then(|n| n.checked_mul(8))
                .ok_or("MV scratch size overflows usize")?;
            sizes.push(pdm_bytes);
            sizes.push(dram_bytes);
            sizes.push(scratch_bytes);
        }
        let mut buffers = vec![0u64; sizes.len()];
        for i in 0..sizes.len() {
            let code = unsafe { (self.cu_mem_alloc)(&mut buffers[i], sizes[i]) };
            if let Err(error) = self.check(code, "cuMemAlloc(state)") {
                for buffer in &buffers[..i] {
                    let _ = unsafe { (self.cu_mem_free)(*buffer) };
                }
                return Err(error);
            }
        }
        let mut lbi_snap: u64 = 0;
        let code = unsafe { (self.cu_mem_alloc)(&mut lbi_snap, lbi_bytes) };
        if let Err(error) = self.check(code, "cuMemAlloc(lbi_snap)") {
            for buffer in &buffers {
                let _ = unsafe { (self.cu_mem_free)(*buffer) };
            }
            return Err(error);
        }
        Ok(GpuState {
            lm0: buffers[0],
            lm1: buffers[1],
            grf0: buffers[2],
            grf1: buffers[3],
            mauf: buffers[4],
            aluf: buffers[5],
            mask: buffers[6],
            t: buffers[7],
            l1bm: buffers[8],
            l2bm: buffers[9],
            lbi: buffers[10],
            lbi_snap,
            mats: buffers[11],
            mreadf: buffers[12],
            bar0: buffers[13],
            bar1: buffers[14],
            dar: buffers[15],
            darbuf: buffers[16],
            dar_addr: buffers[17],
            mv_errors: buffers[18],
            lbf: buffers[19],
            pdm: if want_mv { buffers[20] } else { 0 },
            dram: if want_mv { buffers[21] } else { 0 },
            scratch: if want_mv { buffers[22] } else { 0 },
            dram_longs: if want_mv { dram_longs } else { 0 },
            scratch_longs: if want_mv { scratch_longs } else { 0 },
            free: self.cu_mem_free,
        })
    }

    /// Uploads the four host memories. The slices must have the simulator's sizes.
    pub fn upload_state(
        &self,
        state: &GpuState,
        lm0: &[u32],
        lm1: &[u32],
        grf0: &[u32],
        grf1: &[u32],
    ) -> Result<(), String> {
        let lm = crate::machine::PES * crate::machine::LM_WORDS;
        let grf = crate::machine::PES * crate::machine::GRF_WORDS;
        if lm0.len() != lm || lm1.len() != lm || grf0.len() != grf || grf1.len() != grf {
            return Err("state slices have the wrong length".into());
        }
        self.htod_pe(state.lm0, lm0, crate::machine::LM_WORDS, "upload lm0")?;
        self.htod_pe(state.lm1, lm1, crate::machine::LM_WORDS, "upload lm1")?;
        self.htod_pe(state.grf0, grf0, crate::machine::GRF_WORDS, "upload grf0")?;
        self.htod_pe(state.grf1, grf1, crate::machine::GRF_WORDS, "upload grf1")?;
        let forward = vec![0u32; crate::machine::PES * 16];
        for (pointer, what) in [
            (state.mauf, "upload mauf"),
            (state.aluf, "upload aluf"),
            (state.mask, "upload mask"),
            (state.t, "upload t"),
            (state.mreadf, "upload mreadf"),
            (state.lbf, "upload lbf"),
        ] {
            self.check(
                unsafe {
                    (self.cu_htod)(
                        pointer,
                        forward.as_ptr() as *const c_void,
                        forward.len() * 4,
                    )
                },
                what,
            )?;
        }
        let bar = vec![0u32; crate::machine::PES];
        for (pointer, what) in [
            (state.bar0, "upload bar0"),
            (state.bar1, "upload bar1"),
        ] {
            self.check(
                unsafe {
                    (self.cu_htod)(pointer, bar.as_ptr() as *const c_void, bar.len() * 4)
                },
                what,
            )?;
        }
        let dar = vec![0u32; crate::mv::GROUPS * crate::blocks::DAR_ENTRIES];
        self.check(
            unsafe {
                (self.cu_htod)(state.dar, dar.as_ptr() as *const c_void, dar.len() * 4)
            },
            "upload dar",
        )?;
        let darbuf = vec![0u32; crate::mv::GROUPS * crate::blocks::DARBUF_ENTRIES];
        self.check(
            unsafe {
                (self.cu_htod)(state.darbuf, darbuf.as_ptr() as *const c_void, darbuf.len() * 4)
            },
            "upload darbuf",
        )?;
        let dar_addr = [0u32; 2];
        self.check(
            unsafe {
                (self.cu_htod)(state.dar_addr, dar_addr.as_ptr() as *const c_void, 8)
            },
            "upload dar_addr",
        )?;
        let mv_error = [0u32; 1];
        self.check(
            unsafe {
                (self.cu_htod)(state.mv_errors, mv_error.as_ptr() as *const c_void, 4)
            },
            "upload mv_errors",
        )?;
        let mats = vec![0u32; MAT_WORDS];
        self.check(
            unsafe {
                (self.cu_htod)(
                    state.mats,
                    mats.as_ptr() as *const c_void,
                    mats.len() * 4,
                )
            },
            "upload mats",
        )?;
        self.sync()
    }

    /// Downloads the four device memories.
    pub fn download_state(
        &self,
        state: &GpuState,
        lm0: &mut [u32],
        lm1: &mut [u32],
        grf0: &mut [u32],
        grf1: &mut [u32],
    ) -> Result<(), String> {
        self.dtoh_pe(state.lm0, lm0, crate::machine::LM_WORDS, "download lm0")?;
        self.dtoh_pe(state.lm1, lm1, crate::machine::LM_WORDS, "download lm1")?;
        self.dtoh_pe(state.grf0, grf0, crate::machine::GRF_WORDS, "download grf0")?;
        self.dtoh_pe(state.grf1, grf1, crate::machine::GRF_WORDS, "download grf1")
    }

    /// Uploads the L1BM long words (L1BS x L1BM_LONGS).
    pub fn upload_l1bm(&self, state: &GpuState, words: &[u64]) -> Result<(), String> {
        let count = crate::blocks::L1BS * crate::blocks::L1BM_LONGS;
        if words.len() != count {
            return Err("L1BM slice has the wrong length".into());
        }
        self.check(
            unsafe {
                (self.cu_htod)(
                    state.l1bm,
                    words.as_ptr() as *const c_void,
                    count * 8,
                )
            },
            "upload l1bm",
        )?;
        self.sync()
    }

    /// Downloads the L1BM long words.
    pub fn download_l1bm(&self, state: &GpuState) -> Result<Vec<u64>, String> {
        let count = crate::blocks::L1BS * crate::blocks::L1BM_LONGS;
        let mut out = vec![0u64; count];
        self.check(
            unsafe {
                (self.cu_dtoh)(
                    out.as_mut_ptr() as *mut c_void,
                    state.l1bm,
                    count * 8,
                )
            },
            "download l1bm",
        )?;
        Ok(out)
    }

    /// Uploads the L2BM long words.
    pub fn upload_l2bm(&self, state: &GpuState, words: &[u64]) -> Result<(), String> {
        let count = crate::blocks::L2BS * crate::blocks::L2BM_LONGS;
        if words.len() != count {
            return Err("L2BM slice has the wrong length".into());
        }
        self.check(
            unsafe {
                (self.cu_htod)(
                    state.l2bm,
                    words.as_ptr() as *const c_void,
                    count * 8,
                )
            },
            "upload l2bm",
        )?;
        self.sync()
    }

    /// Downloads the L2BM long words.
    pub fn download_l2bm(&self, state: &GpuState) -> Result<Vec<u64>, String> {
        let count = crate::blocks::L2BS * crate::blocks::L2BM_LONGS;
        let mut out = vec![0u64; count];
        self.check(
            unsafe {
                (self.cu_dtoh)(
                    out.as_mut_ptr() as *mut c_void,
                    state.l2bm,
                    count * 8,
                )
            },
            "download l2bm",
        )?;
        Ok(out)
    }

    /// Uploads the L1BM turnaround registers (`[l1b][cycle][offset]`, 64 per cycle).
    pub fn upload_l1bi(&self, state: &GpuState, words: &[u64]) -> Result<(), String> {
        let count = crate::blocks::L1BS * 4 * 128;
        if words.len() != count {
            return Err("L1BM turnaround slice has the wrong length".into());
        }
        self.check(
            unsafe {
                (self.cu_htod)(
                    state.lbi,
                    words.as_ptr() as *const c_void,
                    count * 8,
                )
            },
            "upload l1bi",
        )?;
        self.sync()
    }

    /// Downloads the L1BM turnaround registers.
    pub fn download_l1bi(&self, state: &GpuState) -> Result<Vec<u64>, String> {
        let count = crate::blocks::L1BS * 4 * 128;
        let mut out = vec![0u64; count];
        self.check(
            unsafe {
                (self.cu_dtoh)(
                    out.as_mut_ptr() as *mut c_void,
                    state.lbi,
                    count * 8,
                )
            },
            "download l1bi",
        )?;
        Ok(out)
    }

    /// Uploads the mask register file (16 entries per PE).
    pub fn upload_mask(&self, state: &GpuState, words: &[u32]) -> Result<(), String> {
        let count = crate::machine::PES * 16;
        if words.len() != count {
            return Err("mask slice has the wrong length".into());
        }
        self.htod_pe(state.mask, words, 16, "upload mask")?;
        self.sync()
    }

    /// Uploads the aluf forwarding register (4 cycles x 4 words per PE).
    pub fn upload_aluf(&self, state: &GpuState, words: &[u32]) -> Result<(), String> {
        self.upload_forward(state.aluf, words, "upload aluf")?;
        self.sync()
    }

    /// Uploads the mauf forwarding register (4 cycles x 4 words per PE).
    pub fn upload_mauf(&self, state: &GpuState, words: &[u32]) -> Result<(), String> {
        self.upload_forward(state.mauf, words, "upload mauf")?;
        self.sync()
    }

    /// Uploads the mreadf forwarding register (4 cycles x 4 words per PE).
    pub fn upload_mreadf(&self, state: &GpuState, words: &[u32]) -> Result<(), String> {
        self.upload_forward(state.mreadf, words, "upload mreadf")?;
        self.sync()
    }

    /// Uploads the L1BM-to-PE forwarding register (4 cycles x 4 words per PE).
    pub fn upload_lbf(&self, state: &GpuState, words: &[u32]) -> Result<(), String> {
        self.upload_forward(state.lbf, words, "upload lbf")?;
        self.sync()
    }

    /// Downloads the L1BM-to-PE forwarding register.
    pub fn download_lbf(&self, state: &GpuState) -> Result<Vec<u32>, String> {
        let mut out = vec![0u32; crate::machine::PES * 16];
        self.dtoh_pe(state.lbf, &mut out, 16, "download lbf")?;
        Ok(out)
    }

    fn upload_forward(&self, pointer: u64, words: &[u32], what: &str) -> Result<(), String> {
        let count = crate::machine::PES * 16;
        if words.len() != count {
            return Err(format!("{what}: slice has the wrong length"));
        }
        self.htod_pe(pointer, words, 16, what)
    }

    /// Uploads the T registers (16 words per PE).
    pub fn upload_t(&self, state: &GpuState, words: &[u32]) -> Result<(), String> {
        let count = crate::machine::PES * 16;
        if words.len() != count {
            return Err("T slice has the wrong length".into());
        }
        self.htod_pe(state.t, words, 16, "upload t")?;
        self.sync()
    }

    /// Uploads all four PDM groups (4 x `mv::PDM_LONGS` long words, group-major).
    pub fn upload_pdm(&self, state: &GpuState, words: &[u64]) -> Result<(), String> {
        let count = crate::mv::GROUPS * crate::mv::PDM_LONGS as usize;
        if state.pdm == 0 {
            return Err("GPU state was allocated without MV support".into());
        }
        if words.len() != count {
            return Err("PDM slice has the wrong length".into());
        }
        self.check(
            unsafe {
                (self.cu_htod)(
                    state.pdm,
                    words.as_ptr() as *const c_void,
                    count * 8,
                )
            },
            "upload pdm",
        )?;
        self.sync()
    }

    /// Downloads all four PDM groups.
    pub fn download_pdm(&self, state: &GpuState) -> Result<Vec<u64>, String> {
        if state.pdm == 0 {
            return Err("GPU state was allocated without MV support".into());
        }
        let count = crate::mv::GROUPS * crate::mv::PDM_LONGS as usize;
        let mut out = vec![0u64; count];
        self.check(
            unsafe {
                (self.cu_dtoh)(
                    out.as_mut_ptr() as *mut c_void,
                    state.pdm,
                    count * 8,
                )
            },
            "download pdm",
        )?;
        Ok(out)
    }

    /// Uploads the truncated device DRAM (4 x `dram_longs`, group-major).
    pub fn upload_dram(&self, state: &GpuState, words: &[u64]) -> Result<(), String> {
        if state.dram == 0 {
            return Err("GPU state was allocated without MV support".into());
        }
        let count = (crate::mv::GROUPS as u64 * state.dram_longs) as usize;
        if words.len() != count {
            return Err("DRAM slice has the wrong length".into());
        }
        self.check(
            unsafe {
                (self.cu_htod)(
                    state.dram,
                    words.as_ptr() as *const c_void,
                    count * 8,
                )
            },
            "upload dram",
        )?;
        self.sync()
    }

    /// Downloads the truncated device DRAM.
    pub fn download_dram(&self, state: &GpuState) -> Result<Vec<u64>, String> {
        if state.dram == 0 {
            return Err("GPU state was allocated without MV support".into());
        }
        let count = (crate::mv::GROUPS as u64 * state.dram_longs) as usize;
        let mut out = vec![0u64; count];
        self.check(
            unsafe {
                (self.cu_dtoh)(
                    out.as_mut_ptr() as *mut c_void,
                    state.dram,
                    count * 8,
                )
            },
            "download dram",
        )?;
        Ok(out)
    }

    /// Uploads one group's DRAM range starting at `offset_longs`.
    pub fn upload_dram_at(
        &self,
        state: &GpuState,
        group: usize,
        offset_longs: u64,
        words: &[u64],
    ) -> Result<(), String> {
        if state.dram == 0 {
            return Err("GPU state was allocated without MV support".into());
        }
        if group >= crate::mv::GROUPS || offset_longs + words.len() as u64 > state.dram_longs {
            return Err("DRAM range is outside the device allocation".into());
        }
        let offset = (group as u64 * state.dram_longs + offset_longs) * 8;
        self.check(
            unsafe {
                (self.cu_htod)(
                    state.dram + offset,
                    words.as_ptr() as *const c_void,
                    words.len() * 8,
                )
            },
            "upload dram range",
        )?;
        self.sync()
    }

    /// Copies `words` into a new device buffer (freed with `free_device`).
    pub fn upload_buffer(&self, words: &[u64]) -> Result<u64, String> {
        let mut p: u64 = 0;
        self.check(unsafe { (self.cu_mem_alloc)(&mut p, words.len().max(1) * 8) }, "cuMemAlloc(buffer)")?;
        self.check(
            unsafe { (self.cu_htod)(p, words.as_ptr() as *const c_void, words.len() * 8) },
            "upload buffer",
        )?;
        self.check(unsafe { (self.cu_sync)() }, "sync buffer upload")?;
        Ok(p)
    }

    /// Frees a buffer from `upload_buffer`.
    pub fn free_device(&self, pointer: u64) {
        unsafe { (self.cu_mem_free)(pointer) };
    }

    /// Enqueues a device-to-device copy of `longs` long words from `src` into
    /// one group's DRAM at `offset_longs`, ordered with the kernels.
    pub fn copy_to_dram_async(
        &self,
        state: &GpuState,
        group: usize,
        offset_longs: u64,
        src: u64,
        longs: usize,
    ) -> Result<(), String> {
        if group >= crate::mv::GROUPS || offset_longs + longs as u64 > state.dram_longs {
            return Err("DRAM range is outside the device allocation".into());
        }
        let dst = state.dram + (group as u64 * state.dram_longs + offset_longs) * 8;
        self.check(
            unsafe {
                (self.cu_dtod_async)(dst as *mut c_void, src as *const c_void, longs * 8, self.stream)
            },
            "cuMemcpyDtoDAsync(dram)",
        )
    }

    /// Enqueues one kernel copying `longs` long words per group from `src`
    /// (the four groups back to back) into every group's DRAM at `offset_longs`.
    pub fn copy_groups_to_dram_async(
        &self,
        state: &GpuState,
        offset_longs: u64,
        src: u64,
        longs: usize,
    ) -> Result<(), String> {
        if offset_longs + longs as u64 > state.dram_longs {
            return Err("DRAM range is outside the device allocation".into());
        }
        let mut dst = state.dram + offset_longs * 8;
        let mut src = src;
        let mut n = longs as u64;
        let mut dst_stride = state.dram_longs;
        let mut src_stride = longs as u64;
        let mut rows = crate::mv::GROUPS as i32;
        let mut args = [
            &mut dst as *mut u64 as *mut c_void,
            &mut src as *mut u64 as *mut c_void,
            &mut n as *mut u64 as *mut c_void,
            &mut dst_stride as *mut u64 as *mut c_void,
            &mut src_stride as *mut u64 as *mut c_void,
            &mut rows as *mut i32 as *mut c_void,
        ];
        let total = (longs * crate::mv::GROUPS) as u32;
        self.check(
            unsafe {
                (self.cu_launch)(
                    self.copy_rows_function,
                    total.div_ceil(256).min(1024),
                    1,
                    1,
                    256,
                    1,
                    1,
                    0,
                    self.stream,
                    args.as_mut_ptr(),
                    std::ptr::null_mut(),
                )
            },
            "cuLaunchKernel(copy_rows_u64)",
        )
    }

    /// Enqueues a copy of `MAT_WORDS` words from `src` into the matrix registers.
    pub fn copy_to_mats_async(&self, state: &GpuState, src: u64) -> Result<(), String> {
        self.check(
            unsafe {
                (self.cu_dtod_async)(state.mats as *mut c_void, src as *const c_void, MAT_WORDS * 4, self.stream)
            },
            "cuMemcpyDtoDAsync(mats)",
        )
    }

    /// Downloads one group's DRAM range starting at `offset_longs`.
    pub fn download_dram_at(
        &self,
        state: &GpuState,
        group: usize,
        offset_longs: u64,
        longs: usize,
    ) -> Result<Vec<u64>, String> {
        if state.dram == 0 {
            return Err("GPU state was allocated without MV support".into());
        }
        if group >= crate::mv::GROUPS || offset_longs + longs as u64 > state.dram_longs {
            return Err("DRAM range is outside the device allocation".into());
        }
        let mut out = vec![0u64; longs];
        let offset = (group as u64 * state.dram_longs + offset_longs) * 8;
        self.check(
            unsafe {
                (self.cu_dtoh)(
                    out.as_mut_ptr() as *mut c_void,
                    state.dram + offset,
                    longs * 8,
                )
            },
            "download dram range",
        )?;
        Ok(out)
    }

    /// Uploads the matrix registers (`[mab][face][physical row][word]`, u32).
    pub fn upload_mats(&self, state: &GpuState, words: &[u32]) -> Result<(), String> {
        if words.len() != MAT_WORDS {
            return Err("matrix slice has the wrong length".into());
        }
        self.check(
            unsafe {
                (self.cu_htod)(
                    state.mats,
                    words.as_ptr() as *const c_void,
                    MAT_WORDS * 4,
                )
            },
            "upload mats",
        )?;
        self.sync()
    }

    /// Downloads the matrix registers.
    pub fn download_mats(&self, state: &GpuState) -> Result<Vec<u32>, String> {
        let mut out = vec![0u32; MAT_WORDS];
        self.check(
            unsafe {
                (self.cu_dtoh)(
                    out.as_mut_ptr() as *mut c_void,
                    state.mats,
                    MAT_WORDS * 4,
                )
            },
            "download mats",
        )?;
        Ok(out)
    }

    /// Downloads the OMR entries (16 per PE).
    pub fn download_mask(&self, state: &GpuState) -> Result<Vec<u32>, String> {
        let mut out = vec![0u32; crate::machine::PES * 16];
        self.dtoh_pe(state.mask, &mut out, 16, "download mask")?;
        Ok(out)
    }

    /// Downloads aluf (4 cycles x 4 words per PE).
    pub fn download_aluf(&self, state: &GpuState) -> Result<Vec<u32>, String> {
        let mut out = vec![0u32; crate::machine::PES * 16];
        self.dtoh_pe(state.aluf, &mut out, 16, "download aluf")?;
        Ok(out)
    }

    /// Downloads mauf (4 cycles x 4 words per PE).
    pub fn download_mauf(&self, state: &GpuState) -> Result<Vec<u32>, String> {
        let mut out = vec![0u32; crate::machine::PES * 16];
        self.dtoh_pe(state.mauf, &mut out, 16, "download mauf")?;
        Ok(out)
    }

    /// Downloads mreadf (4 cycles x 4 words per PE).
    pub fn download_mreadf(&self, state: &GpuState) -> Result<Vec<u32>, String> {
        let mut out = vec![0u32; crate::machine::PES * 16];
        self.dtoh_pe(state.mreadf, &mut out, 16, "download mreadf")?;
        Ok(out)
    }

    /// Downloads the T registers (16 words per PE).
    pub fn download_t(&self, state: &GpuState) -> Result<Vec<u32>, String> {
        let mut out = vec![0u32; crate::machine::PES * 16];
        self.dtoh_pe(state.t, &mut out, 16, "download t")?;
        Ok(out)
    }

    /// Uploads the LM0/LM1 base address registers (`$mb`, `$nb`).
    pub fn upload_bar(&self, state: &GpuState, bar0: &[u32], bar1: &[u32]) -> Result<(), String> {
        let n = crate::machine::PES;
        if bar0.len() != n || bar1.len() != n {
            return Err("BAR slice has the wrong length".into());
        }
        for (pointer, words, what) in [
            (state.bar0, bar0, "upload bar0"),
            (state.bar1, bar1, "upload bar1"),
        ] {
            self.check(
                unsafe { (self.cu_htod)(pointer, words.as_ptr() as *const c_void, n * 4) },
                what,
            )?;
        }
        self.sync()
    }

    /// Downloads the LM0/LM1 base address registers.
    pub fn download_bar(&self, state: &GpuState) -> Result<(Vec<u32>, Vec<u32>), String> {
        let n = crate::machine::PES;
        let mut bar0 = vec![0u32; n];
        let mut bar1 = vec![0u32; n];
        self.check(
            unsafe { (self.cu_dtoh)(bar0.as_mut_ptr() as *mut c_void, state.bar0, n * 4) },
            "download bar0",
        )?;
        self.check(
            unsafe { (self.cu_dtoh)(bar1.as_mut_ptr() as *mut c_void, state.bar1, n * 4) },
            "download bar1",
        )?;
        Ok((bar0, bar1))
    }

    /// Uploads all four group DARs (1024 32-bit entries each, group-major).
    pub fn upload_dar(&self, state: &GpuState, words: &[u32]) -> Result<(), String> {
        let n = crate::mv::GROUPS * crate::blocks::DAR_ENTRIES;
        if words.len() != n {
            return Err("DAR slice has the wrong length".into());
        }
        self.check(
            unsafe { (self.cu_htod)(state.dar, words.as_ptr() as *const c_void, n * 4) },
            "upload dar",
        )?;
        self.sync()
    }

    /// Downloads all four group DARs.
    pub fn download_dar(&self, state: &GpuState) -> Result<Vec<u32>, String> {
        let n = crate::mv::GROUPS * crate::blocks::DAR_ENTRIES;
        let mut out = vec![0u32; n];
        self.check(
            unsafe { (self.cu_dtoh)(out.as_mut_ptr() as *mut c_void, state.dar, n * 4) },
            "download dar",
        )?;
        Ok(out)
    }

    /// Uploads all four group DAR write buffers (512 32-bit address words each).
    pub fn upload_darbuf(&self, state: &GpuState, words: &[u32]) -> Result<(), String> {
        let n = crate::mv::GROUPS * crate::blocks::DARBUF_ENTRIES;
        if words.len() != n {
            return Err("DAR buffer slice has the wrong length".into());
        }
        self.check(
            unsafe { (self.cu_htod)(state.darbuf, words.as_ptr() as *const c_void, n * 4) },
            "upload darbuf",
        )?;
        self.sync()
    }

    /// Downloads all four group DAR write buffers.
    pub fn download_darbuf(&self, state: &GpuState) -> Result<Vec<u32>, String> {
        let n = crate::mv::GROUPS * crate::blocks::DARBUF_ENTRIES;
        let mut out = vec![0u32; n];
        self.check(
            unsafe { (self.cu_dtoh)(out.as_mut_ptr() as *mut c_void, state.darbuf, n * 4) },
            "download darbuf",
        )?;
        Ok(out)
    }

    /// Sets the DAR write address and the DAR buffer read address.
    pub fn upload_dar_addr(&self, state: &GpuState, addr: [u32; 2]) -> Result<(), String> {
        self.check(
            unsafe { (self.cu_htod)(state.dar_addr, addr.as_ptr() as *const c_void, 8) },
            "upload dar_addr",
        )?;
        self.sync()
    }

    /// Reads `[dar_write_addr, darbuf_read_addr]`.
    pub fn download_dar_addr(&self, state: &GpuState) -> Result<[u32; 2], String> {
        let mut out = [0u32; 2];
        self.check(
            unsafe { (self.cu_dtoh)(out.as_mut_ptr() as *mut c_void, state.dar_addr, 8) },
            "download dar_addr",
        )?;
        Ok(out)
    }

    /// Number of indirect MV accesses that fell outside the device DRAM.
    pub fn download_mv_errors(&self, state: &GpuState) -> Result<u32, String> {
        let mut out = [0u32; 1];
        self.check(
            unsafe { (self.cu_dtoh)(out.as_mut_ptr() as *mut c_void, state.mv_errors, 4) },
            "download mv_errors",
        )?;
        Ok(out[0])
    }

    /// Copies the current $lbi into the read snapshot for the next step.
    pub fn snapshot_lbi(&self, state: &GpuState) -> Result<(), String> {
        let bytes = crate::blocks::L1BS * 4 * 128 * 8;
        self.check(
            unsafe { (self.cu_dtod_async)(state.lbi_snap as *mut c_void, state.lbi as *const c_void, bytes, self.stream) },
            "cuMemcpyDtoD(lbi_snap)",
        )
    }

    /// Starts capturing the dedicated stream into a CUDA graph.
    pub fn begin_capture(&self) -> Result<(), String> {
        self.check(
            unsafe { (self.cu_begin_capture)(self.stream, 0) },
            "cuStreamBeginCapture",
        )?;
        self.capturing.set(true);
        Ok(())
    }

    /// Ends capture and returns the graph handle.
    pub fn end_capture(&self) -> Result<CuGraph, String> {
        self.capturing.set(false);
        let mut graph: CuGraph = std::ptr::null_mut();
        self.check(
            unsafe { (self.cu_end_capture)(self.stream, &mut graph) },
            "cuStreamEndCapture",
        )?;
        Ok(graph)
    }

    /// Instantiates a captured graph.
    pub fn instantiate_graph(&self, graph: CuGraph) -> Result<CuGraphExec, String> {
        let mut exec: CuGraphExec = std::ptr::null_mut();
        self.check(
            unsafe { (self.cu_instantiate)(&mut exec, graph, 0) },
            "cuGraphInstantiateWithFlags",
        )?;
        Ok(exec)
    }

    /// Enqueues one replay of an instantiated graph.
    pub fn launch_graph(&self, exec: CuGraphExec) -> Result<(), String> {
        self.check(
            unsafe { (self.cu_graph_launch)(exec, self.stream) },
            "cuGraphLaunch",
        )
    }

    /// Registers per thread, local (spill/stack) bytes per thread and static
    /// shared bytes of the interpreter kernel.
    pub fn program_kernel_resources(&self) -> (i32, i32, i32) {
        let mut regs = 0;
        let mut local = 0;
        let mut shared = 0;
        unsafe {
            (self.cu_func_attr)(&mut regs, 4, self.program_function);
            (self.cu_func_attr)(&mut local, 3, self.program_function);
            (self.cu_func_attr)(&mut shared, 1, self.program_function);
        }
        (regs, local, shared)
    }

    /// Creates a timing event (leaked; intended for profiling runs).
    pub fn event_create(&self) -> Result<CuEvent, String> {
        let mut event: CuEvent = std::ptr::null_mut();
        self.check(unsafe { (self.cu_event_create)(&mut event, 0) }, "cuEventCreate")?;
        Ok(event)
    }

    /// Records an event on the command stream.
    pub fn event_record(&self, event: CuEvent) -> Result<(), String> {
        if self.capturing.get() {
            // CU_EVENT_RECORD_EXTERNAL makes the capture emit a record node.
            return self.check(
                unsafe { (self.cu_event_record_flags)(event, self.stream, 1) },
                "cuEventRecordWithFlags",
            );
        }
        self.check(unsafe { (self.cu_event_record)(event, self.stream) }, "cuEventRecord")
    }

    /// Milliseconds between two recorded events (waits for `end`).
    pub fn event_elapsed_ms(&self, start: CuEvent, end: CuEvent) -> Result<f32, String> {
        // Events recorded inside a captured graph cannot be waited on
        // directly; callers synchronize the context first in that case.
        let _ = unsafe { (self.cu_event_sync)(end) };
        let mut ms = 0f32;
        self.check(
            unsafe { (self.cu_event_elapsed)(&mut ms, start, end) },
            "cuEventElapsedTime",
        )?;
        Ok(ms)
    }

    /// Destroys an instantiated graph and its source graph.
    pub fn destroy_graph(&self, exec: CuGraphExec, graph: CuGraph) {
        unsafe {
            (self.cu_graph_exec_destroy)(exec);
            (self.cu_graph_destroy)(graph);
        }
    }

    /// Waits for all previously enqueued kernels.
    /// Waits until every command issued so far has finished.
    ///
    /// This synchronizes the context rather than the command stream. On the
    /// WSL2 driver (`/dev/dxg`) a stream sync reports success while the work
    /// queued on this stream still has not reached the device: a kernel
    /// launched right after host uploads is then lost, and its writes never
    /// appear in later downloads. Synchronizing the context retires the work
    /// in both cases, and it covers the default stream that the synchronous
    /// `cuMemcpyHtoD_v2`/`cuMemcpyDtoH_v2` uploads and downloads use.
    pub fn sync(&self) -> Result<(), String> {
        // cuCtxSynchronize is not allowed while the stream is capturing; the
        // kernels are only recorded then, so there is nothing to wait for.
        if self.capturing.get() {
            return Ok(());
        }
        self.check(unsafe { (self.cu_sync)() }, "cuCtxSynchronize")
    }

    /// Launches one vector MAU line for all 4,096 PEs and four cycles.
    pub fn run_mau_line(&self, state: &GpuState, line: &MauLine) -> Result<(), String> {
        self.run_mau_line_with(state, line, true)?;
        self.sync()
    }

    /// Launches one vector MAU line, optionally suppressing the `mauf` update (`noforward`).
    pub fn run_mau_line_with(
        &self,
        state: &GpuState,
        line: &MauLine,
        update_forward: bool,
    ) -> Result<(), String> {
        if line.prec > 3 || line.kind > 3 || line.half > 2 || line.ndst > 16 {
            return Err("mau_line descriptor is out of range".into());
        }
        let mut lm0 = state.lm0;
        let mut lm1 = state.lm1;
        let mut grf0 = state.grf0;
        let mut grf1 = state.grf1;
        let mut mauf = state.mauf;
        let mut aluf = state.aluf;
        let mut mask_state = state.mask;
        let mut t = state.t;
        let mut mreadf = state.mreadf;
        let mut lbf = state.lbf;
        let mut bar0 = state.bar0;
        let mut bar1 = state.bar1;
        let mut update_forward = update_forward as i32;
        let mut desc = *line;
        let mut args = [
            &mut lm0 as *mut u64 as *mut c_void,
            &mut lm1 as *mut u64 as *mut c_void,
            &mut grf0 as *mut u64 as *mut c_void,
            &mut grf1 as *mut u64 as *mut c_void,
            &mut mauf as *mut u64 as *mut c_void,
            &mut aluf as *mut u64 as *mut c_void,
            &mut mask_state as *mut u64 as *mut c_void,
            &mut t as *mut u64 as *mut c_void,
            &mut mreadf as *mut u64 as *mut c_void,
            &mut lbf as *mut u64 as *mut c_void,
            &mut bar0 as *mut u64 as *mut c_void,
            &mut bar1 as *mut u64 as *mut c_void,
            &mut update_forward as *mut i32 as *mut c_void,
            &mut desc as *mut MauLine as *mut c_void,
        ];
        let grid = ((crate::machine::PES * 4) as u32 + 255) / 256;
        self.check(
            unsafe {
                (self.cu_launch)(
                    self.mau_function,
                    grid,
                    1,
                    1,
                    256,
                    1,
                    1,
                    0,
                    self.stream,
                    args.as_mut_ptr(),
                    std::ptr::null_mut(),
                )
            },
            "cuLaunchKernel(mau_line)",
        )
    }

    /// Launches one ALU line. One thread handles one MAB so that all inputs of the four PEs
    /// are read before any destination (including msl/msr's neighbour PE) is written.
    pub fn run_alu_line(&self, state: &GpuState, line: &AluLine) -> Result<(), String> {
        self.run_alu_line_with(state, line, true)?;
        self.sync()
    }

    /// Launches one ALU line, optionally suppressing the forwarding-register update
    /// (`noforward`, SDM 3.6.6).
    pub fn run_alu_line_with(
        &self,
        state: &GpuState,
        line: &AluLine,
        update_forward: bool,
    ) -> Result<(), String> {
        let mut lm0 = state.lm0;
        let mut lm1 = state.lm1;
        let mut grf0 = state.grf0;
        let mut grf1 = state.grf1;
        let mut mauf = state.mauf;
        let mut aluf = state.aluf;
        let mut mask = state.mask;
        let mut t = state.t;
        let mut mreadf = state.mreadf;
        let mut lbf = state.lbf;
        let mut bar0 = state.bar0;
        let mut bar1 = state.bar1;
        let mut update_forward = update_forward as i32;
        let mut desc = *line;
        let mut args = [
            &mut lm0 as *mut u64 as *mut c_void,
            &mut lm1 as *mut u64 as *mut c_void,
            &mut grf0 as *mut u64 as *mut c_void,
            &mut grf1 as *mut u64 as *mut c_void,
            &mut mauf as *mut u64 as *mut c_void,
            &mut aluf as *mut u64 as *mut c_void,
            &mut mask as *mut u64 as *mut c_void,
            &mut t as *mut u64 as *mut c_void,
            &mut mreadf as *mut u64 as *mut c_void,
            &mut lbf as *mut u64 as *mut c_void,
            &mut bar0 as *mut u64 as *mut c_void,
            &mut bar1 as *mut u64 as *mut c_void,
            &mut update_forward as *mut i32 as *mut c_void,
            &mut desc as *mut AluDesc as *mut c_void,
        ];
        let grid = (crate::machine::PES / 4) as u32;
        self.check(
            unsafe {
                (self.cu_launch)(
                    self.alu_function,
                    (grid + 255) / 256,
                    1,
                    1,
                    256,
                    1,
                    1,
                    0,
                    self.stream,
                    args.as_mut_ptr(),
                    std::ptr::null_mut(),
                )
            },
            "cuLaunchKernel(alu_line)",
        )
    }

    /// Launches one block-float line (`bfn`/`bfe`). One thread handles one MAB and reads all
    /// four cycles before writing, matching the CPU's read-all-then-write order.
    pub fn run_bfn_line(&self, state: &GpuState, line: &BfnLine) -> Result<(), String> {
        self.run_bfn_line_with(state, line, true)
    }

    /// Launches one block-float line, optionally under `noforward`.
    pub fn run_bfn_line_with(
        &self,
        state: &GpuState,
        line: &BfnLine,
        update_forward: bool,
    ) -> Result<(), String> {
        let mut lm0 = state.lm0;
        let mut lm1 = state.lm1;
        let mut grf0 = state.grf0;
        let mut grf1 = state.grf1;
        let mut mauf = state.mauf;
        let mut aluf = state.aluf;
        let mut mask = state.mask;
        let mut t = state.t;
        let mut mreadf = state.mreadf;
        let mut lbf = state.lbf;
        let mut bar0 = state.bar0;
        let mut bar1 = state.bar1;
        let mut update_forward = update_forward as i32;
        let mut desc = *line;
        let mut args = [
            &mut lm0 as *mut u64 as *mut c_void,
            &mut lm1 as *mut u64 as *mut c_void,
            &mut grf0 as *mut u64 as *mut c_void,
            &mut grf1 as *mut u64 as *mut c_void,
            &mut mauf as *mut u64 as *mut c_void,
            &mut aluf as *mut u64 as *mut c_void,
            &mut mask as *mut u64 as *mut c_void,
            &mut t as *mut u64 as *mut c_void,
            &mut mreadf as *mut u64 as *mut c_void,
            &mut lbf as *mut u64 as *mut c_void,
            &mut bar0 as *mut u64 as *mut c_void,
            &mut bar1 as *mut u64 as *mut c_void,
            &mut update_forward as *mut i32 as *mut c_void,
            &mut desc as *mut AluDesc as *mut c_void,
        ];
        let grid = (crate::machine::PES / 4) as u32;
        self.check(
            unsafe {
                (self.cu_launch)(
                    self.bfn_function,
                    (grid + 255) / 256,
                    1,
                    1,
                    256,
                    1,
                    1,
                    0,
                    self.stream,
                    args.as_mut_ptr(),
                    std::ptr::null_mut(),
                )
            },
            "cuLaunchKernel(bfn_line)",
        )
    }

    /// Launches one L2BM transfer.
    pub fn run_l2_line(&self, state: &GpuState, line: &L2Line) -> Result<(), String> {
        let mut l1bm = state.l1bm;
        let mut l2bm = state.l2bm;
        let mut darbuf = state.darbuf;
        let mut dar = state.dar;
        let mut dar_addr = state.dar_addr;
        let mut op = line.op as i32;
        let mut a0 = line.a0;
        let mut a1 = line.a1;
        let mut l1b = line.l1b as i32;
        let mut mask = line.mask as i32;
        let mut l2b = line.l2b as i32;
        let mut cycles = line.cycles as i32;
        let mut args = [
            &mut l1bm as *mut u64 as *mut c_void,
            &mut l2bm as *mut u64 as *mut c_void,
            &mut darbuf as *mut u64 as *mut c_void,
            &mut dar as *mut u64 as *mut c_void,
            &mut dar_addr as *mut u64 as *mut c_void,
            &mut op as *mut i32 as *mut c_void,
            &mut a0 as *mut u32 as *mut c_void,
            &mut a1 as *mut u32 as *mut c_void,
            &mut l1b as *mut i32 as *mut c_void,
            &mut mask as *mut i32 as *mut c_void,
            &mut l2b as *mut i32 as *mut c_void,
            &mut cycles as *mut i32 as *mut c_void,
        ];
        self.check(
            unsafe {
                (self.cu_launch)(
                    self.l2_function,
                    64,
                    1,
                    1,
                    256,
                    1,
                    1,
                    0,
                    self.stream,
                    args.as_mut_ptr(),
                    std::ptr::null_mut(),
                )
            },
            "cuLaunchKernel(l2_line)",
        )?;
        self.sync()
    }

    /// Launches one L2BM reduction or internal multicast.
    pub fn run_l2_reduce_line(&self, state: &GpuState, line: &L2RedLine) -> Result<(), String> {
        if line.op < 2 && line.bits != 16 && line.bits != 32 && line.bits != 64 {
            return Err(format!("unsupported RRN width {}", line.bits));
        }
        let mut l1bm = state.l1bm;
        let mut l2bm = state.l2bm;
        let mut op = line.op as i32;
        let mut a0 = line.a0;
        let mut a1 = line.a1;
        let mut mask = line.mask as i32;
        let mut immode = line.immode as i32;
        let mut bits = line.bits as i32;
        let mut rrn = line.rrn as i32;
        let mut cycles = line.cycles as i32;
        let mut args = [
            &mut l1bm as *mut u64 as *mut c_void,
            &mut l2bm as *mut u64 as *mut c_void,
            &mut op as *mut i32 as *mut c_void,
            &mut a0 as *mut u32 as *mut c_void,
            &mut a1 as *mut u32 as *mut c_void,
            &mut mask as *mut i32 as *mut c_void,
            &mut immode as *mut i32 as *mut c_void,
            &mut bits as *mut i32 as *mut c_void,
            &mut rrn as *mut i32 as *mut c_void,
            &mut cycles as *mut i32 as *mut c_void,
        ];
        self.check(
            unsafe {
                (self.cu_launch)(
                    self.l2_reduce_function,
                    16,
                    1,
                    1,
                    256,
                    1,
                    1,
                    0,
                    self.stream,
                    args.as_mut_ptr(),
                    std::ptr::null_mut(),
                )
            },
            "cuLaunchKernel(l2_reduce_line)",
        )
    }

    /// Runs the `?mread` that a forwarding step without one performs on `$mreadf`
    /// (machine.rs `implied_mread`).
    pub fn implied_mread(&self, state: &GpuState, exprs: &[Expr], mask: &MaskState) -> Result<(), String> {
        match implied_mread_op(exprs, mask)? {
            GpuOp::MatRead(l, u) => self.run_mat_read_line_with(state, &l, u),
            _ => unreachable!(),
        }
    }

    /// Clears mreadf.
    pub fn clear_mreadf(&self, state: &GpuState) -> Result<(), String> {
        self.zero_forward(state.mreadf)
    }

    /// Clears lbf.
    pub fn clear_lbf(&self, state: &GpuState) -> Result<(), String> {
        self.zero_forward(state.lbf)
    }

    /// Zeroes one forwarding register of every PE (the `zero_mreadf` kernel).
    fn zero_forward(&self, buffer: u64) -> Result<(), String> {
        let mut buffer = buffer;
        let mut args = [&mut buffer as *mut u64 as *mut c_void];
        let grid = ((crate::machine::PES * 16) as u32 + 255) / 256;
        self.check(
            unsafe {
                (self.cu_launch)(
                    self.zero_mreadf_function,
                    grid,
                    1,
                    1,
                    256,
                    1,
                    1,
                    0,
                    self.stream,
                    args.as_mut_ptr(),
                    std::ptr::null_mut(),
                )
            },
            "cuLaunchKernel(zero_mreadf)",
        )
    }

    /// Launches one MV statement. An overlapping `mvp` is run as two passes
    /// through a scratch buffer so that all reads precede all writes, like the
    /// CPU's write list.
    /// The capacity checks of one MV statement against the device state.
    fn check_mv_line(&self, state: &GpuState, line: &MvLine) -> Result<(), String> {
        if state.pdm == 0 || state.dram == 0 {
            return Err("GPU state was allocated without MV support".into());
        }
        for r in [line.src, line.dst] {
            if r.mem == 1 && !r.indirect {
                let end = r.addr.saturating_add(line.size);
                if end > crate::mv::DRAM_LONGS {
                    return Err(format!(
                        "MV DRAM range {}..{} wraps the CPU DRAM",
                        r.addr, end
                    ));
                }
                if end > state.dram_longs {
                    return Err(format!(
                        "MV DRAM range {}..{} exceeds the device DRAM of {} long words",
                        r.addr, end, state.dram_longs
                    ));
                }
            }
        }
        if line.snapshot && line.scratch_longs_needed() > state.scratch_longs {
            return Err(format!(
                "overlapping MV needs {} scratch long words, state has {}",
                line.scratch_longs_needed(),
                state.scratch_longs
            ));
        }
        Ok(())
    }

    pub fn run_mv_line(&self, state: &GpuState, line: &MvLine) -> Result<(), String> {
        if line.mode == MV_MODE_NOP {
            return Ok(());
        }
        self.check_mv_line(state, line)?;
        let total = line.threads();
        if total == 0 {
            return Ok(());
        }
        let grid = total.div_ceil(256);
        if grid > u32::MAX as u64 {
            return Err("MV transfer is too large for a kernel grid".into());
        }
        let grid = grid as u32;
        let phases: &[i32] = if line.snapshot { &[0, 1] } else { &[2] };
        for &phase in phases {
            let mut pdm = state.pdm;
            let mut dram = state.dram;
            let mut l2bm = state.l2bm;
            let mut scratch = state.scratch;
            let mut dram_longs = state.dram_longs;
            let mut mode = line.mode as i32;
            let mut phase = phase;
            let mut parallel = line.parallel as i32;
            let mut src_mem = line.src.mem as i32;
            let mut src_group = line.src.group as i32;
            let mut src_l2b = line.src.l2b as i32;
            let mut src_addr = line.src.addr;
            let mut dst_mem = line.dst.mem as i32;
            let mut dst_group = line.dst.group as i32;
            let mut dst_l2b = line.dst.l2b as i32;
            let mut dst_addr = line.dst.addr;
            let mut size = line.size;
            let mut rrn_op = line.rrn_op as i32;
            let mut rrn_bits = line.rrn_bits as i32;
            let mut dar = state.dar;
            let mut mv_errors = state.mv_errors;
            let mut src_indirect = line.src.indirect as i32;
            let mut dst_indirect = line.dst.indirect as i32;
            let mut nd = line.nd;
            let mut args = [
                &mut pdm as *mut u64 as *mut c_void,
                &mut dram as *mut u64 as *mut c_void,
                &mut l2bm as *mut u64 as *mut c_void,
                &mut scratch as *mut u64 as *mut c_void,
                &mut dram_longs as *mut u64 as *mut c_void,
                &mut mode as *mut i32 as *mut c_void,
                &mut phase as *mut i32 as *mut c_void,
                &mut parallel as *mut i32 as *mut c_void,
                &mut src_mem as *mut i32 as *mut c_void,
                &mut src_group as *mut i32 as *mut c_void,
                &mut src_l2b as *mut i32 as *mut c_void,
                &mut src_addr as *mut u64 as *mut c_void,
                &mut dst_mem as *mut i32 as *mut c_void,
                &mut dst_group as *mut i32 as *mut c_void,
                &mut dst_l2b as *mut i32 as *mut c_void,
                &mut dst_addr as *mut u64 as *mut c_void,
                &mut size as *mut u64 as *mut c_void,
                &mut rrn_op as *mut i32 as *mut c_void,
                &mut rrn_bits as *mut i32 as *mut c_void,
                &mut dar as *mut u64 as *mut c_void,
                &mut mv_errors as *mut u64 as *mut c_void,
                &mut src_indirect as *mut i32 as *mut c_void,
                &mut dst_indirect as *mut i32 as *mut c_void,
                &mut nd as *mut u64 as *mut c_void,
            ];
            self.check(
                unsafe {
                    (self.cu_launch)(
                        self.mv_function,
                        grid,
                        1,
                        1,
                        256,
                        1,
                        1,
                        0,
                        self.stream,
                        args.as_mut_ptr(),
                        std::ptr::null_mut(),
                    )
                },
                "cuLaunchKernel(mv_line)",
            )?;
        }
        self.sync()
    }

    /// Launches one PE-to-L1BM transfer.
    pub fn run_l1_write_line(&self, state: &GpuState, line: &L1WriteLine) -> Result<(), String> {
        self.run_l1_write_line_with(state, line, true)?;
        self.sync()
    }

    /// Launches one PE-to-L1BM transfer, optionally suppressing the `$lbi`
    /// update (`noforward`).
    pub fn run_l1_write_line_with(
        &self,
        state: &GpuState,
        line: &L1WriteLine,
        update_lbi: bool,
    ) -> Result<(), String> {
        if line.wl != 2 && line.wl != 4 {
            return Err(format!("unsupported L1BM access length {}", line.wl));
        }
        let mut lm0 = state.lm0;
        let mut lm1 = state.lm1;
        let mut grf0 = state.grf0;
        let mut grf1 = state.grf1;
        let mut t = state.t;
        let mut mauf = state.mauf;
        let mut aluf = state.aluf;
        let mut mreadf = state.mreadf;
        let mut lbf = state.lbf;
        let mut omr = state.mask;
        let mut l1bm = state.l1bm;
        let mut lbi = state.lbi;
        let mut bar0 = state.bar0;
        let mut bar1 = state.bar1;
        let mut update_lbi = update_lbi as i32;
        let mut op = line.op as i32;
        let mut mab = line.mab as i32;
        let mut mabdiff = line.mabdiff as i32;
        let mut has_addr = line.addr.is_some() as i32;
        let mut addr = line.addr.unwrap_or(0);
        let mut dwl = line.wl as i32;
        let mut smem = line.src.mem as i32;
        let mut s = line.src.base;
        let mut swl = line.src.wl as i32;
        let mut st = line.src.t_indirect as i32;
        let mut sma = madpe_arg(line.src.madpe);
        let mut two_src = line.two_src as i32;
        let mut fk = line.flush.kind as i32;
        let mut fe = line.flush.entry as i32;
        let mut fp = line.flush.pattern as i32;
        let mut fll = line.flush.ll as i32;
        let mut bits = line.bits as i32;
        let mut rrn = line.rrn as i32;
        let mut round_it = line.round as i32;
        let mut ext = line.ext as i32;
        let mut cycles = line.cycles as i32;
        let mut args = [
            &mut lm0 as *mut u64 as *mut c_void,
            &mut lm1 as *mut u64 as *mut c_void,
            &mut grf0 as *mut u64 as *mut c_void,
            &mut grf1 as *mut u64 as *mut c_void,
            &mut t as *mut u64 as *mut c_void,
            &mut mauf as *mut u64 as *mut c_void,
            &mut aluf as *mut u64 as *mut c_void,
            &mut mreadf as *mut u64 as *mut c_void,
            &mut lbf as *mut u64 as *mut c_void,
            &mut omr as *mut u64 as *mut c_void,
            &mut l1bm as *mut u64 as *mut c_void,
            &mut lbi as *mut u64 as *mut c_void,
            &mut bar0 as *mut u64 as *mut c_void,
            &mut bar1 as *mut u64 as *mut c_void,
            &mut update_lbi as *mut i32 as *mut c_void,
            &mut op as *mut i32 as *mut c_void,
            &mut mab as *mut i32 as *mut c_void,
            &mut mabdiff as *mut i32 as *mut c_void,
            &mut has_addr as *mut i32 as *mut c_void,
            &mut addr as *mut u32 as *mut c_void,
            &mut dwl as *mut i32 as *mut c_void,
            &mut smem as *mut i32 as *mut c_void,
            &mut s[0] as *mut u32 as *mut c_void,
            &mut s[1] as *mut u32 as *mut c_void,
            &mut s[2] as *mut u32 as *mut c_void,
            &mut s[3] as *mut u32 as *mut c_void,
            &mut swl as *mut i32 as *mut c_void,
            &mut st as *mut i32 as *mut c_void,
            &mut sma as *mut i32 as *mut c_void,
            &mut two_src as *mut i32 as *mut c_void,
            &mut bits as *mut i32 as *mut c_void,
            &mut rrn as *mut i32 as *mut c_void,
            &mut round_it as *mut i32 as *mut c_void,
            &mut ext as *mut i32 as *mut c_void,
            &mut fk as *mut i32 as *mut c_void,
            &mut fe as *mut i32 as *mut c_void,
            &mut fp as *mut i32 as *mut c_void,
            &mut fll as *mut i32 as *mut c_void,
            &mut cycles as *mut i32 as *mut c_void,
        ];
        self.check(
            unsafe {
                (self.cu_launch)(
                    self.l1_write_function,
                    1,
                    1,
                    1,
                    256,
                    1,
                    1,
                    0,
                    self.stream,
                    args.as_mut_ptr(),
                    std::ptr::null_mut(),
                )
            },
            "cuLaunchKernel(l1_write_line)",
        )
    }

    /// Launches one L1BM-to-PE read line, including all PE destinations and
    /// their masks.
    pub fn run_l1_read_line(&self, state: &GpuState, line: &L1ReadLine) -> Result<(), String> {
        if line.wl != 2 && line.wl != 4 {
            return Err(format!("unsupported L1BM access length {}", line.wl));
        }
        if line.ndst == 0 || line.ndst as usize > 4 {
            return Err(format!("unsupported L1BM destination count {}", line.ndst));
        }
        let mut lm0 = state.lm0;
        let mut lm1 = state.lm1;
        let mut grf0 = state.grf0;
        let mut grf1 = state.grf1;
        let mut t = state.t;
        let mut l1bm = state.l1bm;
        let mut lbi = state.lbi;
        let mut omr = state.mask;
        let mut lbf = state.lbf;
        let mut bar0 = state.bar0;
        let mut bar1 = state.bar1;
        let mut op = line.op as i32;
        let mut has_addr = line.addr.is_some() as i32;
        let mut addr = line.addr.unwrap_or(0);
        let mut mabdiff = line.mabdiff as i32;
        let mut wl = line.wl as i32;
        let mut ndst = line.ndst as i32;
        let mut dm = [0i32; 4];
        let mut db = [[0u32; 4]; 4];
        let mut dw = [0i32; 4];
        let mut mk = [0i32; 4];
        let mut mke = [0i32; 4];
        let mut mkp = [0i32; 4];
        let mut mkl = [0i32; 4];
        let mut dt = [0i32; 4];
        let mut dma = [0i32; 4];
        for i in 0..4 {
            let d = line.dsts[i];
            dm[i] = d.dst.mem as i32;
            db[i] = d.dst.base;
            dw[i] = d.dst.wl as i32;
            mk[i] = d.mask.kind as i32;
            mke[i] = d.mask.entry as i32;
            mkp[i] = d.mask.pattern as i32;
            mkl[i] = d.mask.ll as i32;
            dt[i] = d.dst.t_indirect as i32;
            dma[i] = madpe_arg(d.dst.madpe);
        }
        let mut fk = line.flush.kind as i32;
        let mut fe = line.flush.entry as i32;
        let mut fp = line.flush.pattern as i32;
        let mut fll = line.flush.ll as i32;
        let mut args: Vec<*mut c_void> = vec![
            &mut lm0 as *mut u64 as *mut c_void,
            &mut lm1 as *mut u64 as *mut c_void,
            &mut grf0 as *mut u64 as *mut c_void,
            &mut grf1 as *mut u64 as *mut c_void,
            &mut t as *mut u64 as *mut c_void,
            &mut l1bm as *mut u64 as *mut c_void,
            &mut lbi as *mut u64 as *mut c_void,
            &mut omr as *mut u64 as *mut c_void,
            &mut lbf as *mut u64 as *mut c_void,
            &mut bar0 as *mut u64 as *mut c_void,
            &mut bar1 as *mut u64 as *mut c_void,
            &mut op as *mut i32 as *mut c_void,
            &mut has_addr as *mut i32 as *mut c_void,
            &mut addr as *mut u32 as *mut c_void,
            &mut mabdiff as *mut i32 as *mut c_void,
            &mut wl as *mut i32 as *mut c_void,
            &mut ndst as *mut i32 as *mut c_void,
        ];
        for i in 0..4 {
            args.push(&mut dm[i] as *mut i32 as *mut c_void);
            for j in 0..4 {
                args.push(&mut db[i][j] as *mut u32 as *mut c_void);
            }
            args.push(&mut dw[i] as *mut i32 as *mut c_void);
            args.push(&mut mk[i] as *mut i32 as *mut c_void);
            args.push(&mut mke[i] as *mut i32 as *mut c_void);
            args.push(&mut mkp[i] as *mut i32 as *mut c_void);
            args.push(&mut mkl[i] as *mut i32 as *mut c_void);
            args.push(&mut dt[i] as *mut i32 as *mut c_void);
            args.push(&mut dma[i] as *mut i32 as *mut c_void);
        }
        args.push(&mut fk as *mut i32 as *mut c_void);
        args.push(&mut fe as *mut i32 as *mut c_void);
        args.push(&mut fp as *mut i32 as *mut c_void);
        args.push(&mut fll as *mut i32 as *mut c_void);
        let grid = (crate::machine::PES as u32 + 255) / 256;
        let launch_code = unsafe {
            (self.cu_launch)(
                self.l1_function,
                grid,
                1,
                1,
                256,
                1,
                1,
                0,
                self.stream,
                args.as_mut_ptr(),
                std::ptr::null_mut(),
            )
        };
        self.check(launch_code, "cuLaunchKernel(l1_read_line)")?;
        self.sync()
    }

    /// Launches one matrix-register write (`dmwrite`/`fmwrite`/`gmwrite`/`hmwrite`).
    pub fn run_mat_write_line(&self, state: &GpuState, line: &MatWriteLine) -> Result<(), String> {
        if line.prec > 3 || line.side > 1 {
            return Err("mat_write_line descriptor is out of range".into());
        }
        let mut lm0 = state.lm0;
        let mut lm1 = state.lm1;
        let mut grf0 = state.grf0;
        let mut grf1 = state.grf1;
        let mut mauf = state.mauf;
        let mut aluf = state.aluf;
        let mut mats = state.mats;
        let mut t = state.t;
        let mut mreadf = state.mreadf;
        let mut lbf = state.lbf;
        let mut bar0 = state.bar0;
        let mut bar1 = state.bar1;
        let mut desc = *line;
        let mut args = [
            &mut lm0 as *mut u64 as *mut c_void,
            &mut lm1 as *mut u64 as *mut c_void,
            &mut grf0 as *mut u64 as *mut c_void,
            &mut grf1 as *mut u64 as *mut c_void,
            &mut mauf as *mut u64 as *mut c_void,
            &mut aluf as *mut u64 as *mut c_void,
            &mut mats as *mut u64 as *mut c_void,
            &mut t as *mut u64 as *mut c_void,
            &mut mreadf as *mut u64 as *mut c_void,
            &mut lbf as *mut u64 as *mut c_void,
            &mut bar0 as *mut u64 as *mut c_void,
            &mut bar1 as *mut u64 as *mut c_void,
            &mut desc as *mut MatWriteLine as *mut c_void,
        ];
        let grid = (crate::machine::PES as u32 + 255) / 256;
        self.check(
            unsafe {
                (self.cu_launch)(
                    self.mat_write_function,
                    grid,
                    1,
                    1,
                    256,
                    1,
                    1,
                    0,
                    self.stream,
                    args.as_mut_ptr(),
                    std::ptr::null_mut(),
                )
            },
            "cuLaunchKernel(mat_write_line)",
        )?;
        self.sync()
    }

    /// Launches one matrix-register read (`dmread`/`fmread`/`gmread`/`hmread`).
    pub fn run_mat_read_line(&self, state: &GpuState, line: &MatReadLine) -> Result<(), String> {
        self.run_mat_read_line_with(state, line, true)?;
        self.sync()
    }

    /// Launches one matrix-register read, optionally suppressing the `mreadf` update.
    pub fn run_mat_read_line_with(
        &self,
        state: &GpuState,
        line: &MatReadLine,
        update_forward: bool,
    ) -> Result<(), String> {
        if line.prec > 3 || line.side > 1 || line.ndst > 16 {
            return Err("mat_read_line descriptor is out of range".into());
        }
        let mut lm0 = state.lm0;
        let mut lm1 = state.lm1;
        let mut grf0 = state.grf0;
        let mut grf1 = state.grf1;
        let mut mreadf = state.mreadf;
        let mut lbf = state.lbf;
        let mut mask = state.mask;
        let mut t = state.t;
        let mut mats = state.mats;
        let mut bar0 = state.bar0;
        let mut bar1 = state.bar1;
        let mut update_forward = update_forward as i32;
        let mut desc = *line;
        let mut args = [
            &mut lm0 as *mut u64 as *mut c_void,
            &mut lm1 as *mut u64 as *mut c_void,
            &mut grf0 as *mut u64 as *mut c_void,
            &mut grf1 as *mut u64 as *mut c_void,
            &mut mreadf as *mut u64 as *mut c_void,
            &mut lbf as *mut u64 as *mut c_void,
            &mut mask as *mut u64 as *mut c_void,
            &mut t as *mut u64 as *mut c_void,
            &mut mats as *mut u64 as *mut c_void,
            &mut bar0 as *mut u64 as *mut c_void,
            &mut bar1 as *mut u64 as *mut c_void,
            &mut update_forward as *mut i32 as *mut c_void,
            &mut desc as *mut MatReadLine as *mut c_void,
        ];
        let grid = (crate::machine::PES as u32 + 255) / 256;
        self.check(
            unsafe {
                (self.cu_launch)(
                    self.mat_read_function,
                    grid,
                    1,
                    1,
                    256,
                    1,
                    1,
                    0,
                    self.stream,
                    args.as_mut_ptr(),
                    std::ptr::null_mut(),
                )
            },
            "cuLaunchKernel(mat_read_line)",
        )
    }

    /// Launches one matrix MAU line (`dmfma`/`fmmul`/`gmfma`/`hmfma` and friends).
    pub fn run_mat_mau_line(&self, state: &GpuState, line: &MatMauLine) -> Result<(), String> {
        self.run_mat_mau_line_with(state, line, true)?;
        self.sync()
    }

    /// Launches one matrix MAU line, optionally suppressing the `mauf` update.
    pub fn run_mat_mau_line_with(
        &self,
        state: &GpuState,
        line: &MatMauLine,
        update_forward: bool,
    ) -> Result<(), String> {
        if line.prec > 3 || line.side > 1 || line.kind > 3 || line.half > 2 || line.ndst > 16 {
            return Err("mat_mau_line descriptor is out of range".into());
        }
        let mut lm0 = state.lm0;
        let mut lm1 = state.lm1;
        let mut grf0 = state.grf0;
        let mut grf1 = state.grf1;
        let mut mauf = state.mauf;
        let mut aluf = state.aluf;
        let mut mask = state.mask;
        let mut t = state.t;
        let mut mreadf = state.mreadf;
        let mut lbf = state.lbf;
        let mut mats = state.mats;
        let mut bar0 = state.bar0;
        let mut bar1 = state.bar1;
        let mut update_forward = update_forward as i32;
        let mut desc = *line;
        let mut args = [
            &mut lm0 as *mut u64 as *mut c_void,
            &mut lm1 as *mut u64 as *mut c_void,
            &mut grf0 as *mut u64 as *mut c_void,
            &mut grf1 as *mut u64 as *mut c_void,
            &mut mauf as *mut u64 as *mut c_void,
            &mut aluf as *mut u64 as *mut c_void,
            &mut mask as *mut u64 as *mut c_void,
            &mut t as *mut u64 as *mut c_void,
            &mut mreadf as *mut u64 as *mut c_void,
            &mut lbf as *mut u64 as *mut c_void,
            &mut mats as *mut u64 as *mut c_void,
            &mut bar0 as *mut u64 as *mut c_void,
            &mut bar1 as *mut u64 as *mut c_void,
            &mut update_forward as *mut i32 as *mut c_void,
            &mut desc as *mut MatMauLine as *mut c_void,
        ];
        let grid = ((crate::machine::PES / 4) as u32 + 255) / 256;
        self.check(
            unsafe {
                (self.cu_launch)(
                    self.mat_mau_function,
                    grid,
                    1,
                    1,
                    256,
                    1,
                    1,
                    0,
                    self.stream,
                    args.as_mut_ptr(),
                    std::ptr::null_mut(),
                )
            },
            "cuLaunchKernel(mat_mau_line)",
        )
    }

    /// Runs the f32 vfma kernel over three equal-length input slices.
    pub fn vfma_f32(&self, a: &[u32], b: &[u32], c: &[u32]) -> Result<Vec<u32>, String> {
        let n = a.len();
        if b.len() != n || c.len() != n {
            return Err("vfma slices differ in length".into());
        }
        if n == 0 {
            return Ok(Vec::new());
        }
        let size = n * 4;
        let mut buffers = [0u64; 4];
        for buffer in &mut buffers {
            self.check(unsafe { (self.cu_mem_alloc)(buffer, size) }, "cuMemAlloc")?;
        }
        let result = (|| -> Result<(), String> {
            self.check(unsafe { (self.cu_htod)(buffers[0], a.as_ptr() as *const c_void, size) }, "upload a")?;
            self.check(unsafe { (self.cu_htod)(buffers[1], b.as_ptr() as *const c_void, size) }, "upload b")?;
            self.check(unsafe { (self.cu_htod)(buffers[2], c.as_ptr() as *const c_void, size) }, "upload c")?;
            let args = [
                &mut buffers[0] as *mut u64 as *mut c_void,
                &mut buffers[1] as *mut u64 as *mut c_void,
                &mut buffers[2] as *mut u64 as *mut c_void,
                &mut buffers[3] as *mut u64 as *mut c_void,
            ];
            let mut count = n as i32;
            let mut all = [
                args[0], args[1], args[2], args[3],
                &mut count as *mut i32 as *mut c_void,
            ];
            let grid = ((n as u32) + 255) / 256;
            self.check(
                unsafe {
                    (self.cu_launch)(
                        self.function,
                        grid,
                        1,
                        1,
                        256,
                        1,
                        1,
                        0,
                        std::ptr::null_mut(),
                        all.as_mut_ptr(),
                        std::ptr::null_mut(),
                    )
                },
                "cuLaunchKernel",
            )?;
            self.check(unsafe { (self.cu_sync)() }, "cuCtxSynchronize")?;
            Ok(())
        })();
        let mut out = vec![0u32; n];
        if result.is_ok() {
            self.check(
                unsafe { (self.cu_dtoh)(out.as_mut_ptr() as *mut c_void, buffers[3], size) },
                "download",
            )?;
        }
        for buffer in buffers {
            let _ = unsafe { (self.cu_mem_free)(buffer) };
        }
        result.map(|()| out)
    }
}

impl Drop for Gpu {
    fn drop(&mut self) {
        unsafe { (self.cu_ctx_destroy)(self.context) };
    }
}

#[cfg(test)]
mod mv_tests {
    use super::*;
    use crate::mv::parse;

    fn descriptor(text: &str) -> Option<MvLine> {
        mv_line_from_mv(&parse(text).unwrap())
    }

    #[test]
    fn mv_descriptors() {
        let line = descriptor("mvp/n64i9f $p0@0 $lc0@2.1").unwrap();
        assert_eq!(line.mode, MV_MODE_P);
        assert!(!line.parallel);
        assert!(!line.snapshot);
        assert_eq!(line.size, 64);
        assert_eq!((line.src.mem, line.src.group), (0, 0));
        assert_eq!((line.dst.mem, line.dst.group, line.dst.l2b), (2, 2, 1));

        let line = descriptor("mvp/n256i9f $d0 $lc0@.0").unwrap();
        assert!(line.parallel);
        assert_eq!(line.size, 256);
        assert_eq!(line.src.mem, 1);

        // A remainder below 64 long words is ignored, as in the CPU.
        assert_eq!(descriptor("mvp/n100i9f $d0 $lc0@.0").unwrap().size, 64);

        let line = descriptor("mvp/n64i9f $p0@0 $p16@0").unwrap();
        assert!(line.snapshot);
        assert_eq!(line.scratch_longs_needed(), 64);
        assert!(!descriptor("mvp/n64i9f $p0@0 $p16@1").unwrap().snapshot);
        assert!(!descriptor("mvp/n64i9f $d0@0 $lc0@0.0").unwrap().snapshot);

        let line = descriptor("mvb2/n512i9f $d112000 $lc0").unwrap();
        assert_eq!(line.mode, MV_MODE_B2);
        assert_eq!(line.threads(), 4 * 512);
        assert_eq!(line.dram_longs_needed(), 112512);

        let line = descriptor("mvrffadd/n64i9f $lc0 $p0@0").unwrap();
        assert_eq!(line.mode, MV_MODE_R_PDM);
        assert_eq!((line.rrn_op, line.rrn_bits), (0, 32));
        let line = descriptor("mvr4dmax/n64i9f $lc0 $d0").unwrap();
        assert_eq!(line.mode, MV_MODE_R4);
        assert_eq!((line.rrn_op, line.rrn_bits), (1, 64));

        let line = descriptor("mvp/n256nd4 $p1600@1 $di512@2").unwrap();
        assert!(line.dst.indirect);
        assert!(line.uses_indirect());
        assert_eq!(line.nd, 4);
        assert_eq!(line.dst.addr, 512);
        assert_eq!(line.dram_longs_needed(), 1);
        let line = descriptor("mvp/n64 $p0@0 $di7@1").unwrap();
        assert_eq!(line.nd, 0);
        assert!(line.uses_indirect());
        assert!(descriptor("mvp/n64i9f $p0@0 $lc0@.0").is_none());
        assert!(descriptor("mvb/n64i9f $p0@0 $d0@0").is_none());
        assert_eq!(descriptor("mvnop").unwrap().mode, MV_MODE_NOP);
    }
}

fn load_nvrtc() -> Result<Library, String> {
    if let Ok(path) = std::env::var("NVRTC_LIB") {
        return unsafe { Library::new(path) }.map_err(|e| format!("NVRTC_LIB: {e}"));
    }
    let home = std::env::var("HOME").unwrap_or_default();
    let candidates = [
        format!("{home}/.local/lib/python3.10/site-packages/nvidia/cuda_nvrtc/lib/libnvrtc.so.12"),
        format!("{home}/.local/lib/python3.11/site-packages/nvidia/cuda_nvrtc/lib/libnvrtc.so.12"),
        format!("{home}/.local/lib/python3.12/site-packages/nvidia/cuda_nvrtc/lib/libnvrtc.so.12"),
    ];
    for path in candidates {
        if Path::new(&path).exists() {
            return unsafe { Library::new(&path) }.map_err(|e| format!("{path}: {e}"));
        }
    }
    unsafe { Library::new("libnvrtc.so.12") }.map_err(|e| format!("libnvrtc.so.12: {e}"))
}
