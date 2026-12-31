"""Canonical manifest of Phase 1 golden test cases (synthetic + PULP common_cells)."""

CC_ROOT = "tests/corpus/pulp_common_cells"
CC_INC = f"+incdir+{CC_ROOT}/include"
CC_PKG = f"{CC_ROOT}/src/cc_pkg.sv"
CC_WRAP = f"{CC_ROOT}/cc_wrappers.sv"

GOLDEN_CASES = [
    {
        "case_id": "t01_basic_comb",
        "top": "t01_basic_comb",
        "args": [],
        "files": ["tests/rtl/t01_basic_comb.sv"],
        "terminal_only": True,
    },
    {
        "case_id": "t02_mux_priority",
        "top": "t02_mux_priority",
        "args": [],
        "files": ["tests/rtl/t02_mux_priority.sv"],
        "terminal_only": True,
    },
    {
        "case_id": "t03_arith_param",
        "top": "t03_arith_param",
        "args": [],
        "files": ["tests/rtl/t03_arith_param.sv"],
        "terminal_only": True,
    },
    {
        "case_id": "t04_generate_hier",
        "top": "t04_generate_hier",
        "args": [],
        "files": ["tests/rtl/t04_generate_hier.sv"],
        "terminal_only": True,
    },
    {
        "case_id": "t04_generate_hier_u_wide",
        "top": "t04_generate_hier",
        "args": ["--hier", "u_wide"],
        "files": ["tests/rtl/t04_generate_hier.sv"],
        "terminal_only": True,
    },
    {
        "case_id": "t05_packed_struct",
        "top": "t05_packed_struct",
        "args": [],
        "files": ["tests/rtl/t05_packed_struct.sv"],
        "terminal_only": True,
    },
    {
        "case_id": "t06_functions_loops",
        "top": "t06_functions_loops",
        "args": [],
        "files": ["tests/rtl/t06_functions_loops.sv"],
        "terminal_only": True,
    },
    {
        "case_id": "t07_prefix_dyn",
        "top": "t07_prefix_dyn",
        "args": [],
        "files": ["tests/rtl/t07_prefix_dyn.sv"],
        "terminal_only": True,
    },
    {
        "case_id": "t08_autobind_child",
        "top": "t08_autobind_child",
        "args": [],
        "files": ["tests/rtl/t08_autobind_sentinel.sv"],
        "terminal_only": True,
    },
    {
        "case_id": "t09_reconv_loop",
        "top": "t09_reconv_loop",
        "args": [],
        "files": ["tests/rtl/t09_reconv_loop.sv"],
        "terminal_only": True,
    },
    {
        "case_id": "wrap_cc_lzc32",
        "top": "wrap_cc_lzc32",
        "args": ["-DSYNTHESIS", CC_INC],
        "files": [CC_PKG, f"{CC_ROOT}/src/cc_lzc.sv", CC_WRAP],
        "terminal_only": True,
    },
    {
        "case_id": "wrap_cc_popcount32",
        "top": "wrap_cc_popcount32",
        "args": ["-DSYNTHESIS", CC_INC],
        "files": [CC_PKG, f"{CC_ROOT}/src/cc_popcount.sv", CC_WRAP],
        "terminal_only": True,
    },
    {
        "case_id": "wrap_cc_rr_arb8",
        "top": "wrap_cc_rr_arb8",
        "args": ["-DSYNTHESIS", CC_INC],
        "files": [CC_PKG, f"{CC_ROOT}/src/cc_lzc.sv", f"{CC_ROOT}/src/cc_rr_arb_tree.sv", CC_WRAP],
        "terminal_only": True,
    },
    {
        "case_id": "wrap_cc_onehot_to_bin16",
        "top": "wrap_cc_onehot_to_bin16",
        "args": ["-DSYNTHESIS", CC_INC],
        "files": [f"{CC_ROOT}/src/cc_onehot_to_bin.sv", CC_WRAP],
        "terminal_only": True,
    },
    {
        "case_id": "wrap_cc_ecc_enc32",
        "top": "wrap_cc_ecc_enc32",
        "args": ["-DSYNTHESIS", CC_INC],
        "files": [CC_PKG, f"{CC_ROOT}/src/cc_ecc_encode.sv", CC_WRAP],
        "terminal_only": True,
    },
    {
        "case_id": "wrap_cc_counter16",
        "top": "wrap_cc_counter16",
        "args": ["-DSYNTHESIS", CC_INC],
        "files": [f"{CC_ROOT}/src/cc_delta_counter.sv", f"{CC_ROOT}/src/cc_counter.sv", CC_WRAP],
        "terminal_only": True,
    },
    {
        "case_id": "wrap_cc_fifo8",
        "top": "wrap_cc_fifo8",
        "args": ["-DSYNTHESIS", CC_INC],
        "files": [CC_PKG, f"{CC_ROOT}/src/cc_fifo.sv", CC_WRAP],
        "terminal_only": True,
    },
    {
        "case_id": "wrap_cc_gray2bin16",
        "top": "wrap_cc_gray2bin16",
        "args": ["-DSYNTHESIS", CC_INC],
        "files": [f"{CC_ROOT}/src/cc_gray_to_binary.sv", CC_WRAP],
        "terminal_only": True,
    },
]

# Pre-existing real open-source gaps tracked for future Phase 2 waves.
KNOWN_PHASE2_XFAILS = []
