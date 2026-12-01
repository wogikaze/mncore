//! PE memory writes under masks, replayed against values recorded with the official emulator.
//!
//! Each `pemem_reference/<name>.vsm` is a test program of mncore-fpga's WP14 generator
//! (`mncore/sim/tb/pemem/gen_tests.py`: random initial data, the body with two nops after each
//! word, `d get` of the space the body writes). `<name>.tsv` holds what the official emulator
//! (gpfn3_package_main, judge v20240826) prints for it: space, location, long word address, value.
//! The simulator diverged on all but `bar_imr_lmb_lo`:
//!
//! - `mask_t_pat`, `t_mask_zero_cycles`: a T write under a long word mask writes nothing in a
//!   cycle whose four flags are 0, not even the LSB long word.
//! - `omr_bar_mask`, `bar_imr_lmb_hi`, `bar_imr_mb` (`bar_imr_lmb_lo` passed before):
//!   `$mb` / `$lmb` under a mask follow the flag of the half word holding the 12 bits only.
//! - `omr_same_step`: `/$imr9` in the step that writes `$omr9` uses the value before the step.
mod common;

#[test]
fn masked_pe_memory_writes_match_the_official_emulator() {
    common::check_reference(
        "pemem_reference",
        &[
            "mask_t_pat",
            "t_mask_zero_cycles",
            "omr_bar_mask",
            "bar_imr_lmb_hi",
            "bar_imr_lmb_lo",
            "bar_imr_mb",
            "omr_same_step",
        ],
    );
}
