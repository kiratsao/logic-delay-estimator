# Upstream Provenance: `pulp-platform/common_cells`

- **Repository**: https://github.com/pulp-platform/common_cells
- **Pinned Commit**: `1adcbe9310df0486372aece00843cb9bb19e2278`
- **License**: Solderpad Hardware License v0.51 (`SHL-0.51`, Apache-2.0 compatible; see `LICENSE`)
- **Lineage Group**: PULP family — **calibration / development corpus only**. Keep lowRISC (`Ibex` / `OpenTitan`) strictly separated as blind holdout per `docs/BLUEPRINT.md` §11.1.
- **Included Files** (unmodified verbatim copies):
  - `LICENSE`
  - `include/common_cells/assertions.svh`
  - `include/common_cells/registers.svh`
  - `include/common_cells/deprecated/registers.svh`
  - `src/cc_pkg.sv`
  - `src/cc_lzc.sv`
  - `src/cc_popcount.sv`
  - `src/cc_rr_arb_tree.sv`
  - `src/cc_ecc_encode.sv`
  - `src/cc_onehot_to_bin.sv`
- **Local Wrapper**: `cc_wrappers.sv` (fixed-width top wrappers for regression testing; not part of upstream).
