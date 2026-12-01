//! The matrix register and the matrix MAU, replayed against values recorded with the official
//! emulator (gpfn3_package_main, judge v20240826; see tests/common).
//!
//! `mat_*` and `mfma_hr` are test programs of mncore-fpga's WP36 generator
//! (`mncore/sim/tb/mat/gen_mat.py`), `dmfma_drop` one MAB of its `probe_mat.py num d` with the
//! drop kind (seed 2), and `mreadf_kinds` a probe of `$mreadf` after every kind of word. The
//! simulator diverged on each of them:
//!
//! - `mat_mreadf`, `mreadf_kinds`: a word without `?mread` (but not nop or noforward) still does
//!   the transposed read its MAUC fields describe and writes it to `$mreadf`.
//! - `mat_rw_d`: `?mwrite` with `e` keeps the sign of a zero (`-0` is `0x8000...`).
//! - `mat_rw_mix`: an h two-row `?mwrite` to an odd row writes from the even row below.
//! - `mfma_hr`, `dmfma_drop`: the matrix adder drops the dot product when c is far above it
//!   (h: lead(c) - Ep >= 30, d: >= 57).
//! - `fmmulr`, `gmmulr`, `fmfmar` (block-float rows from `fbfn` / `gbfn`): `r` rounds f and g
//!   matrix products to half, two halves in the upper word of each long word.
//! - `mwrite_hr`: `hmwrite` with `r` rounds the singles to half with the ALU `r` rule (no flush
//!   to zero, -0 and the mantissa of infinity kept).
mod common;

#[test]
fn matrix_register_and_matrix_mau_match_the_official_emulator() {
    common::check_reference(
        "matrix_reference",
        &[
            "mat_mreadf",
            "mreadf_kinds",
            "mat_rw_d",
            "mat_rw_mix",
            "mfma_hr",
            "dmfma_drop",
            "fmmulr",
            "mwrite_hr",
            "gmmulr",
            "fmfmar",
        ],
    );
}
