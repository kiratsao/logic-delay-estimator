"""Deterministic SV-2017 generators, 5-style family, scrambler, and expr fuzzer.

All generated SystemVerilog avoids lowRISC/Ibex/OpenTitan lineage and is strictly
ASCII, LF-only, no TAB, no trailing whitespace, with trailing LF.
"""

import hashlib
import random
import re

SV_KEYWORDS = frozenset({
    "accept_on", "alias", "always", "always_comb", "always_ff", "always_latch",
    "and", "assert", "assign", "assume", "automatic", "before", "begin", "bind",
    "bins", "binsof", "bit", "break", "buf", "bufif0", "bufif1", "byte", "case",
    "casex", "casez", "cell", "chandle", "checker", "class", "clocking", "cmos",
    "config", "const", "constraint", "context", "continue", "cover", "covergroup",
    "coverpoint", "cross", "deassign", "default", "defparam", "design", "disable",
    "dist", "do", "edge", "else", "end", "endcase", "endchecker", "endclass",
    "endclocking", "endconfig", "endfunction", "endgenerate", "endgroup",
    "endinterface", "endmodule", "endpackage", "endprimitive", "endprogram",
    "endproperty", "endspecify", "endsequence", "endtable", "endtask", "enum",
    "event", "eventually", "expect", "export", "extends", "extern", "final",
    "first_match", "for", "force", "foreach", "forever", "fork", "forkjoin",
    "function", "generate", "genvar", "global", "highz0", "highz1", "if", "iff",
    "ifnone", "ignore_bins", "illegal_bins", "implements", "implies", "import",
    "incdir", "include", "initial", "inout", "input", "inside", "instance", "int",
    "integer", "interconnect", "interface", "intersect", "join", "join_any",
    "join_none", "large", "let", "liblist", "library", "local", "localparam",
    "logic", "longint", "macromodule", "matches", "medium", "modport", "module",
    "nand", "negedge", "nettype", "new", "nexttime", "nmos", "nor",
    "noshowcancelled", "not", "notif0", "notif1", "null", "or", "output",
    "package", "packed", "parameter", "pmos", "posedge", "primitive", "priority",
    "program", "property", "protected", "pull0", "pull1", "pulldown", "pullup",
    "pulsestyle_ondetect", "pulsestyle_onevent", "pure", "rand", "randc",
    "randcase", "randsequence", "rcmos", "real", "realtime", "ref", "reg",
    "reject_on", "release", "repeat", "restrict", "return", "rnmos", "rpmos",
    "rtran", "rtranif0", "rtranif1", "s_always", "s_eventually", "s_nexttime",
    "s_until", "s_until_with", "scalared", "sequence", "shortint", "shortreal",
    "showcancelled", "signed", "small", "soft", "solve", "specify", "specparam",
    "static", "string", "strong", "strong0", "strong1", "struct", "super",
    "supply0", "supply1", "sync_accept_on", "sync_reject_on", "table", "tagged",
    "task", "this", "throughout", "time", "timeprecision", "timeunit", "tran",
    "tranif0", "tranif1", "tri", "tri0", "tri1", "triand", "trior", "trireg",
    "type", "typedef", "union", "unique", "unique0", "unsigned", "until",
    "until_with", "untyped", "use", "uwire", "var", "vectored", "virtual", "void",
    "wait", "wait_order", "wand", "weak", "weak0", "weak1", "while", "wildcard",
    "wire", "with", "within", "wor", "xnor", "xor",
    # Common macro/assertion names or SV types kept safe if bare
    "SYNTHESIS",
})

_SV_BUILTIN_METHODS = frozenset({
    "or", "and", "xor", "sum", "product", "next", "prev", "first", "last",
    "num", "name", "size", "index", "min", "max", "unique", "find",
})


def _clog2(n):
    if n <= 1:
        return 1
    return (n - 1).bit_length()


def gen_cam_priority(n_entries, width=8, module_name=None, style="rev_overwrite"):
    """Generate an N-entry CAM tag match + priority encoder (log N target)."""
    mod = module_name or f"cam_prio_{n_entries}"
    iw = _clog2(n_entries)
    if style == "rev_overwrite":
        loop_hdr = f"    for (i = {n_entries - 1}; i >= 0; i = i - 1) begin\n"
        cond_line = "      if (match_vec[i]) begin\n"
        break_line = ""
    elif style == "break_loop":
        loop_hdr = f"    for (i = 0; i < {n_entries}; i = i + 1) begin\n"
        cond_line = "      if (match_vec[i]) begin\n"
        break_line = "        break;\n"
    elif style == "sticky_flag":
        loop_hdr = f"    for (i = 0; i < {n_entries}; i = i + 1) begin\n"
        cond_line = "      if (!hit_v_d && match_vec[i]) begin\n"
        break_line = ""
    else:
        raise ValueError(f"Unsupported CAM priority style: {style!r}")
    return (
        f"module {mod} (\n"
        f"  input  logic clk,\n"
        f"  input  logic rst_n,\n"
        f"  input  logic [{n_entries - 1}:0] valid,\n"
        f"  input  logic [{n_entries * width - 1}:0] tags,\n"
        f"  input  logic [{n_entries * width - 1}:0] datas,\n"
        f"  input  logic [{width - 1}:0] key,\n"
        f"  output logic hit_v_q,\n"
        f"  output logic [{iw - 1}:0] hit_idx_q,\n"
        f"  output logic [{width - 1}:0] hit_data_q\n"
        f");\n"
        f"  logic [{n_entries - 1}:0] match_vec;\n"
        f"  logic hit_v_d;\n"
        f"  logic [{iw - 1}:0] hit_idx_d;\n"
        f"  logic [{width - 1}:0] hit_data_d;\n"
        f"  genvar gi;\n"
        f"  generate\n"
        f"    for (gi = 0; gi < {n_entries}; gi = gi + 1) begin : g_cmp\n"
        f"      assign match_vec[gi] = valid[gi] && (tags[gi * {width} +: {width}] == key);\n"
        f"    end\n"
        f"  endgenerate\n"
        f"  integer i;\n"
        f"  always_comb begin\n"
        f"    hit_v_d = 1'b0;\n"
        f"    hit_idx_d = '0;\n"
        f"    hit_data_d = '0;\n"
        f"{loop_hdr}"
        f"{cond_line}"
        f"        hit_v_d = 1'b1;\n"
        f"        hit_idx_d = i[{iw - 1}:0];\n"
        f"        hit_data_d = datas[i * {width} +: {width}];\n"
        f"{break_line}"
        f"      end\n"
        f"    end\n"
        f"  end\n"
        f"  always_ff @(posedge clk or negedge rst_n) begin\n"
        f"    if (!rst_n) begin\n"
        f"      hit_v_q <= 1'b0;\n"
        f"      hit_idx_q <= '0;\n"
        f"      hit_data_q <= '0;\n"
        f"    end else begin\n"
        f"      hit_v_q <= hit_v_d;\n"
        f"      hit_idx_q <= hit_idx_d;\n"
        f"      hit_data_q <= hit_data_d;\n"
        f"    end\n"
        f"  end\n"
        f"endmodule\n"
    )


def gen_wide_onehot_mux(n_ways, width=16, module_name=None):
    """Generate an N-way one-hot bypass mux (OR-reduction of masked ways)."""
    mod = module_name or f"wide_oh_mux_{n_ways}"
    terms = [f"(sel[{i}] ? ways[{i * width} +: {width}] : {width}'d0)" for i in range(n_ways)]
    expr = " |\n    ".join(terms)
    return (
        f"module {mod} (\n"
        f"  input  logic clk,\n"
        f"  input  logic rst_n,\n"
        f"  input  logic [{n_ways - 1}:0] sel,\n"
        f"  input  logic [{n_ways * width - 1}:0] ways,\n"
        f"  output logic [{width - 1}:0] mux_q\n"
        f");\n"
        f"  logic [{width - 1}:0] mux_d;\n"
        f"  assign mux_d =\n"
        f"    {expr};\n"
        f"  always_ff @(posedge clk or negedge rst_n) begin\n"
        f"    if (!rst_n) mux_q <= '0;\n"
        f"    else mux_q <= mux_d;\n"
        f"  end\n"
        f"endmodule\n"
    )


def gen_serial_carry_chain(n_stages, width=8, module_name=None):
    """Generate a genuine multi-bit serial loop-carry chain (O(N) scaling)."""
    if width < 2:
        raise ValueError("width must be >= 2 for rotate-add carry chain")
    mod = module_name or f"serial_chain_{n_stages}"
    lines = [
        f"module {mod} (",
        f"  input  logic clk,",
        f"  input  logic rst_n,",
        f"  input  logic [{width - 1}:0] seed_val,",
        f"  input  logic [{n_stages * width - 1}:0] in_vec,",
        f"  output logic [{width - 1}:0] chain_q",
        f");",
        f"  logic [{width - 1}:0] st [{n_stages + 1}];",
        f"  assign st[0] = seed_val;",
    ]
    for k in range(n_stages):
        lo = k * width
        lines.append(
            f"  assign st[{k + 1}] = (st[{k}] + in_vec[{lo} +: {width}]) ^ "
            f"{{st[{k}][{width - 2}:0], st[{k}][{width - 1}]}};"
        )
    lines.extend([
        f"  always_ff @(posedge clk or negedge rst_n) begin",
        f"    if (!rst_n) chain_q <= '0;",
        f"    else chain_q <= st[{n_stages}];",
        f"  end",
        f"endmodule",
    ])
    return "\n".join(lines) + "\n"


def gen_age_matrix_select(n_entries, module_name=None):
    """Generate an N-entry oldest-ready age-matrix wakeup/select unit."""
    mod = module_name or f"age_select_{n_entries}"
    lines = [
        f"module {mod} (",
        f"  input  logic clk,",
        f"  input  logic rst_n,",
        f"  input  logic [{n_entries - 1}:0] req,",
        f"  input  logic [{n_entries * n_entries - 1}:0] older,",
        f"  output logic [{n_entries - 1}:0] grant_q",
        f");",
        f"  logic [{n_entries - 1}:0] grant_d;",
    ]
    for i in range(n_entries):
        blockers = [
            f"(req[{j}] && older[{j * n_entries + i}])"
            for j in range(n_entries)
            if j != i
        ]
        if blockers:
            blk_expr = " || ".join(blockers)
            lines.append(f"  assign grant_d[{i}] = req[{i}] && !({blk_expr});")
        else:
            lines.append(f"  assign grant_d[{i}] = req[{i}];")
    lines.extend([
        f"  always_ff @(posedge clk or negedge rst_n) begin",
        f"    if (!rst_n) grant_q <= '0;",
        f"    else grant_q <= grant_d;",
        f"  end",
        f"endmodule",
    ])
    return "\n".join(lines) + "\n"


def gen_icg_enable_cone(width=16, enable_depth=4, module_name=None):
    """Generate self-hold and sync-clear self-hold flops with a deep enable cone."""
    mod = module_name or f"icg_cone_w{width}_d{enable_depth}"
    lines = [
        f"module {mod} (",
        f"  input  logic clk,",
        f"  input  logic rst_n,",
        f"  input  logic clr,",
        f"  input  logic [{width - 1}:0] a,",
        f"  input  logic [{width - 1}:0] b,",
        f"  input  logic [{width - 1}:0] c,",
        f"  input  logic [{width - 1}:0] d,",
        f"  output logic [{width - 1}:0] q_hold,",
        f"  output logic [{width - 1}:0] q_clr",
        f");",
        f"  logic [{width - 1}:0] en_s [0:{enable_depth}];",
        f"  assign en_s[0] = a ^ b;",
    ]
    for s in range(enable_depth):
        rhs = (
            f"(en_s[{s}] + c)" if s % 2 == 0 else f"(en_s[{s}] ^ (b + {width}'d{s + 3}))"
        )
        lines.append(f"  assign en_s[{s + 1}] = {rhs};")
    lines.extend([
        f"  logic en_deep;",
        f"  assign en_deep = (en_s[{enable_depth}] == c);",
        f"  always_ff @(posedge clk or negedge rst_n) begin",
        f"    if (!rst_n) begin",
        f"      q_hold <= '0;",
        f"      q_clr <= '0;",
        f"    end else begin",
        f"      if (en_deep) q_hold <= d;",
        f"      if (clr) q_clr <= '0;",
        f"      else if (en_deep) q_clr <= d;",
        f"    end",
        f"  end",
        f"endmodule",
    ])
    return "\n".join(lines) + "\n"


def gen_calib_alu_mix(module_name="calib_alu_mix"):
    """Generate a calibration block with 6 distinct shallow/mid/deep bus stems."""
    return (
        f"module {module_name} (\n"
        f"  input  logic clk,\n"
        f"  input  logic rst_n,\n"
        f"  input  logic [1:0] sel,\n"
        f"  input  logic [31:0] x,\n"
        f"  input  logic [31:0] y,\n"
        f"  input  logic [31:0] z,\n"
        f"  output logic [7:0] xor_q,\n"
        f"  output logic [7:0] mux4_q,\n"
        f"  output logic [7:0] add8_q,\n"
        f"  output logic addcmp16_q,\n"
        f"  output logic [15:0] mul8_q,\n"
        f"  output logic [31:0] deep32_q\n"
        f");\n"
        f"  logic [7:0] xor_d, mux4_d, add8_d;\n"
        f"  logic addcmp16_d;\n"
        f"  logic [15:0] mul8_d;\n"
        f"  logic [31:0] s1, s2, s3, deep32_d;\n"
        f"  assign xor_d = x[7:0] ^ y[7:0];\n"
        f"  assign mux4_d = (sel == 2'd0) ? x[7:0] :\n"
        f"                  (sel == 2'd1) ? y[7:0] :\n"
        f"                  (sel == 2'd2) ? z[7:0] : (x[7:0] & y[7:0]);\n"
        f"  assign add8_d = x[7:0] + y[7:0];\n"
        f"  assign addcmp16_d = (x[15:0] + y[15:0]) > z[15:0];\n"
        f"  assign mul8_d = x[7:0] * y[7:0];\n"
        f"  assign s1 = x + y;\n"
        f"  assign s2 = (s1 + z) ^ {{s1[15:0], s1[31:16]}};\n"
        f"  assign s3 = s2 + (x ^ z);\n"
        f"  assign deep32_d = (s3 + y) ^ (s2 + {{s3[7:0], s3[31:8]}});\n"
        f"  always_ff @(posedge clk or negedge rst_n) begin\n"
        f"    if (!rst_n) begin\n"
        f"      xor_q <= '0;\n"
        f"      mux4_q <= '0;\n"
        f"      add8_q <= '0;\n"
        f"      addcmp16_q <= 1'b0;\n"
        f"      mul8_q <= '0;\n"
        f"      deep32_q <= '0;\n"
        f"    end else begin\n"
        f"      xor_q <= xor_d;\n"
        f"      mux4_q <= mux4_d;\n"
        f"      add8_q <= add8_d;\n"
        f"      addcmp16_q <= addcmp16_d;\n"
        f"      mul8_q <= mul8_d;\n"
        f"      deep32_q <= deep32_d;\n"
        f"    end\n"
        f"  end\n"
        f"endmodule\n"
    )


def gen_five_style_family(extra_stage=False):
    """Return 5 functionally equivalent SV-2017 modules with identical ports."""
    tail_assign = "  assign d_out = ((base + (a & c)) ^ (b | d)) + 8'h5a;\n" if extra_stage else "  assign d_out = base;\n"
    tail_comb = "    d_out = ((base + (a & c)) ^ (b | d)) + 8'h5a;\n" if extra_stage else "    d_out = base;\n"
    tail_fn = "    fn_eval = ((base + (x0 & x2)) ^ (x1 | x3)) + 8'h5a;\n" if extra_stage else "    fn_eval = base;\n"
    tail_ps = "    d_out = ((base + (ops.v0 & ops.v2)) ^ (ops.v1 | ops.v3)) + 8'h5a;\n" if extra_stage else "    d_out = base;\n"
    tail_gen = "  assign d_out = ((base + (a & c)) ^ (b | d)) + 8'h5a;\n" if extra_stage else "  assign d_out = base;\n"

    ports = (
        "  input  logic       clk,\n"
        "  input  logic       rst_n,\n"
        "  input  logic [1:0] sel,\n"
        "  input  logic [7:0] a,\n"
        "  input  logic [7:0] b,\n"
        "  input  logic [7:0] c,\n"
        "  input  logic [7:0] d,\n"
        "  output logic [7:0] q\n"
    )
    ff_blk = (
        "  always_ff @(posedge clk or negedge rst_n) begin\n"
        "    if (!rst_n) q <= 8'd0;\n"
        "    else q <= d_out;\n"
        "  end\n"
        "endmodule\n"
    )

    s_assign = (
        f"module style_assign (\n{ports});\n"
        "  logic [7:0] base, d_out;\n"
        "  assign base = (sel == 2'd0) ? (a + b) :\n"
        "                (sel == 2'd1) ? (b ^ c) :\n"
        "                (sel == 2'd2) ? (c - d) : (a & d);\n"
        f"{tail_assign}{ff_blk}"
    )

    s_comb = (
        f"module style_always_comb (\n{ports});\n"
        "  logic [7:0] base, d_out;\n"
        "  always_comb begin\n"
        "    case (sel)\n"
        "      2'd0: base = a + b;\n"
        "      2'd1: base = b ^ c;\n"
        "      2'd2: base = c - d;\n"
        "      default: base = a & d;\n"
        "    endcase\n"
        f"{tail_comb}"
        "  end\n"
        f"{ff_blk}"
    )

    s_func = (
        f"module style_function (\n{ports});\n"
        "  function automatic [7:0] fn_eval(\n"
        "    input [1:0] s,\n"
        "    input [7:0] x0,\n"
        "    input [7:0] x1,\n"
        "    input [7:0] x2,\n"
        "    input [7:0] x3\n"
        "  );\n"
        "    reg [7:0] base;\n"
        "    begin\n"
        "      if (s == 2'd0) base = x0 + x1;\n"
        "      else if (s == 2'd1) base = x1 ^ x2;\n"
        "      else if (s == 2'd2) base = x2 - x3;\n"
        "      else base = x0 & x3;\n"
        f"{tail_fn}"
        "    end\n"
        "  endfunction\n"
        "  logic [7:0] d_out;\n"
        "  assign d_out = fn_eval(sel, a, b, c, d);\n"
        f"{ff_blk}"
    )

    s_packed = (
        f"module style_packed_struct (\n{ports});\n"
        "  typedef struct packed {\n"
        "    logic [7:0] v0;\n"
        "    logic [7:0] v1;\n"
        "    logic [7:0] v2;\n"
        "    logic [7:0] v3;\n"
        "  } ops_t;\n"
        "  ops_t ops;\n"
        "  logic [7:0] base, d_out;\n"
        "  always_comb begin\n"
        "    ops.v0 = a;\n"
        "    ops.v1 = b;\n"
        "    ops.v2 = c;\n"
        "    ops.v3 = d;\n"
        "    unique case (sel)\n"
        "      2'd0: base = ops.v0 + ops.v1;\n"
        "      2'd1: base = ops.v1 ^ ops.v2;\n"
        "      2'd2: base = ops.v2 - ops.v3;\n"
        "      default: base = ops.v0 & ops.v3;\n"
        "    endcase\n"
        f"{tail_ps}"
        "  end\n"
        f"{ff_blk}"
    )

    s_gen = (
        f"module style_generate_for (\n{ports});\n"
        "  logic [7:0] t0, t1, t2, t3, base, d_out;\n"
        "  assign t0 = a + b;\n"
        "  assign t1 = b ^ c;\n"
        "  assign t2 = c - d;\n"
        "  assign t3 = a & d;\n"
        "  genvar gi;\n"
        "  generate\n"
        "    for (gi = 0; gi < 8; gi = gi + 1) begin : g_bit\n"
        "      assign base[gi] = (sel == 2'd0) ? t0[gi] :\n"
        "                        (sel == 2'd1) ? t1[gi] :\n"
        "                        (sel == 2'd2) ? t2[gi] : t3[gi];\n"
        "    end\n"
        "  endgenerate\n"
        f"{tail_gen}{ff_blk}"
    )

    return {
        "style_assign": s_assign,
        "style_always_comb": s_comb,
        "style_function": s_func,
        "style_packed_struct": s_packed,
        "style_generate_for": s_gen,
    }


_TOKEN_RE = re.compile(
    r"(?P<block_cmt>/\*.*?\*/)"
    r"|(?P<line_cmt>//[^\n]*)"
    r"|(?P<pp_line>^[ \t]*`(?:[^\n\\]|\\(?:\r\n|.)|\\$)*)"
    r"|(?P<string>\"(?:\\.|[^\"\\])*\")"
    r"|(?P<macro_use>`[A-Za-z_][A-Za-z0-9_]*)"
    r"|(?P<sys_id>\$[A-Za-z_][A-Za-z0-9_$]*)"
    r"|(?P<sized_lit>\d*\s*'[sS]?[bBoOdDhH][0-9a-fA-F_xXzZ?]+)"
    r"|(?P<unbased_lit>'[01xXzZ])"
    r"|(?P<num_lit>\d+(?:\.\d+)?(?:[eE][+-]?\d+)?)"
    r"|(?P<ident>[A-Za-z_][A-Za-z0-9_]*)"
    r"|(?P<other>.)",
    re.DOTALL | re.MULTILINE,
)


def _prev_non_ws_index(text, start):
    i = start - 1
    while i >= 0 and text[i] in " \t\r\n":
        i -= 1
    return i


def _prev_non_ws_char(text, start):
    i = _prev_non_ws_index(text, start)
    return text[i] if i >= 0 else ""


def _next_non_ws_char(text, end):
    n = len(text)
    i = end
    while i < n and text[i] in " \t\r\n":
        i += 1
    return text[i] if i < n else ""


def _is_builtin_method_call(txt, start, end, tok):
    if tok not in _SV_BUILTIN_METHODS:
        return False
    if _next_non_ws_char(txt, end) != "(":
        return False
    dot_idx = _prev_non_ws_index(txt, start)
    if dot_idx < 0 or txt[dot_idx] != ".":
        return False
    before_dot_idx = _prev_non_ws_index(txt, dot_idx)
    if before_dot_idx < 0:
        return False
    c = txt[before_dot_idx]
    return c.isalnum() or c in "_$])"


def scramble_sv_sources(files_dict, seed, preserve=()):
    """Deterministically scramble SV identifiers across files_dict.

    Preserves comments, preprocessor directives (including backslash-continued
    multiline defines), macro uses, string literals, system calls, numeric
    literals, SV keywords, built-in method calls on expressions (not named port
    connections), and caller-supplied preserve names.
    Returns (scrambled_files_dict, rename_map).
    """
    keep = SV_KEYWORDS | frozenset(preserve)
    tag = hashlib.sha256(f"lde_scramble:{seed}".encode("ascii")).hexdigest()[:6]
    rng = random.Random(seed)
    seen_ids = []
    seen_set = set()

    for path in sorted(files_dict.keys()):
        txt = files_dict[path]
        for m in _TOKEN_RE.finditer(txt):
            if m.lastgroup != "ident":
                continue
            tok = m.group(0)
            if tok in keep:
                continue
            if _is_builtin_method_call(txt, m.start(), m.end(), tok):
                continue
            if tok not in seen_set:
                seen_set.add(tok)
                seen_ids.append(tok)

    rng.shuffle(seen_ids)
    rename_map = {}
    used_targets = set(seen_set) | set(keep)
    idx = 0
    for ident in seen_ids:
        while True:
            cand = f"id_{tag}_{idx}"
            idx += 1
            if cand not in used_targets:
                used_targets.add(cand)
                rename_map[ident] = cand
                break

    scrambled = {}
    for path in sorted(files_dict.keys()):
        txt = files_dict[path]
        out = []
        for m in _TOKEN_RE.finditer(txt):
            if m.lastgroup == "ident":
                tok = m.group(0)
                if tok in rename_map and not _is_builtin_method_call(txt, m.start(), m.end(), tok):
                    out.append(rename_map[tok])
                else:
                    out.append(tok)
            else:
                out.append(m.group(0))
        scrambled[path] = "".join(out)
    return scrambled, rename_map


def remap_endpoint_name(endpoint, rename_map):
    """Rewrite dotted endpoint segments through rename_map preserving indices and _dpin."""
    ep = str(endpoint)
    suffix = ""
    if ep.endswith("_dpin"):
        ep = ep[:-5]
        suffix = "_dpin"
    parts = ep.split(".")
    remapped = []
    for part in parts:
        bracket_idx = part.find("[")
        if bracket_idx >= 0:
            head = part[:bracket_idx]
            tail = part[bracket_idx:]
            remapped.append(rename_map.get(head, head) + tail)
        else:
            remapped.append(rename_map.get(part, part))
    return ".".join(remapped) + suffix


def gen_random_sv_expr_module(seed, count=10, module_name="fuzz_expr_top"):
    """Generate a seed-isolated 2-state SV-2017 random expression module."""
    rng = random.Random(seed)
    lines = [
        f"module {module_name} (",
        "  input  logic clk,",
        "  input  logic rst_n,",
        "  input  logic [15:0] a,",
        "  input  logic [15:0] b,",
        "  input  logic [15:0] c,",
        "  input  logic [3:0]  sh,",
    ]
    for i in range(count):
        comma = "," if i < count - 1 else ""
        lines.append(f"  output logic [15:0] y{i}_q{comma}")
    lines.append(");")
    for i in range(count):
        kind = rng.randrange(7)
        c_mask = rng.randint(1, 0xFFFF)
        c_pat = rng.randint(0, 0xFFFF) & c_mask
        c_add = rng.randint(0, 255)
        lo = rng.randint(0, 8)
        if kind == 0:
            expr = f"(a + b) ^ (c + 16'd{c_add})"
        elif kind == 1:
            expr = f"((a & 16'h{c_mask:04x}) == 16'h{c_pat:04x}) ? (b - c) : (a | c)"
        elif kind == 2:
            expr = f"($signed(a[7:0]) > $signed(b[7:0])) ? (a << sh[1:0]) : (b >> sh[1:0])"
        elif kind == 3:
            expr = f"({{8'd0, a[{lo} +: 8]}} + {{8'd0, b[{lo} +: 8]}}) & 16'h{c_mask:04x}"
        elif kind == 4:
            expr = f"((a ^ b) | (c & ~a)) + ($unsigned(b[7:0]) + 16'd{c_add})"
        elif kind == 5:
            expr = f"($signed({{8'd0, a[7:0]}}) < $signed(c)) ? (a - b) : (c ^ (b >> sh[2:0]))"
        else:
            expr = f"(sh[0] ? (a + c) : (b + 16'd{c_add})) ^ (sh[1] ? (b & c) : (a | 16'h{c_mask:04x}))"
        lines.append(f"  logic [15:0] y{i}_d;")
        lines.append(f"  assign y{i}_d = {expr};")
    lines.extend([
        "  always_ff @(posedge clk or negedge rst_n) begin",
        "    if (!rst_n) begin",
    ])
    for i in range(count):
        lines.append(f"      y{i}_q <= 16'd0;")
    lines.append("    end else begin")
    for i in range(count):
        lines.append(f"      y{i}_q <= y{i}_d;")
    lines.extend([
        "    end",
        "  end",
        "endmodule",
    ])
    return "\n".join(lines) + "\n"


def gen_five_style_verilator_tb(module_name, n_vectors=256, seed=2026):
    """Generate a deterministic Verilator C++ testbench for a 5-style module."""
    return (
        "#include <cstdint>\n"
        "#include <cstdio>\n"
        f"#include \"V{module_name}.h\"\n"
        "#include \"verilated.h\"\n"
        "\n"
        "int main(int argc, char** argv) {\n"
        "  Verilated::commandArgs(argc, argv);\n"
        f"  V{module_name} top;\n"
        "  top.clk = 0; top.rst_n = 0; top.sel = 0; top.a = 0; top.b = 0; top.c = 0; top.d = 0;\n"
        "  top.eval(); top.clk = 1; top.eval(); top.clk = 0; top.rst_n = 1;\n"
        f"  uint64_t state = 0x{seed & 0xFFFFFFFF:08x}ULL ^ 0x9e3779b97f4a7c15ULL;\n"
        "  uint64_t fnv = 1469598103934665603ULL;\n"
        f"  for (int i = 0; i < {n_vectors}; ++i) {{\n"
        "    state = state * 6364136223846793005ULL + 1442695040888963407ULL;\n"
        "    top.sel = static_cast<uint8_t>((state >> 56) & 0x3);\n"
        "    top.a = static_cast<uint8_t>((state >> 48) & 0xFF);\n"
        "    top.b = static_cast<uint8_t>((state >> 40) & 0xFF);\n"
        "    top.c = static_cast<uint8_t>((state >> 32) & 0xFF);\n"
        "    top.d = static_cast<uint8_t>((state >> 24) & 0xFF);\n"
        "    top.clk = 0; top.eval();\n"
        "    top.clk = 1; top.eval();\n"
        "    fnv ^= static_cast<uint64_t>(top.q);\n"
        "    fnv *= 1099511628211ULL;\n"
        "  }\n"
        "  std::printf(\"%016llx\\n\", static_cast<unsigned long long>(fnv));\n"
        "  return 0;\n"
        "}\n"
    )


def gen_fuzz_verilator_tb(module_name, count=10, n_vectors=128, seed=2026):
    """Generate a deterministic Verilator C++ testbench for gen_random_sv_expr_module."""
    fnv_lines = "\n".join(
        f"    fnv ^= static_cast<uint64_t>(top.y{i}_q);\n    fnv *= 1099511628211ULL;"
        for i in range(count)
    )
    return (
        "#include <cstdint>\n"
        "#include <cstdio>\n"
        f"#include \"V{module_name}.h\"\n"
        "#include \"verilated.h\"\n"
        "\n"
        "int main(int argc, char** argv) {\n"
        "  Verilated::commandArgs(argc, argv);\n"
        f"  V{module_name} top;\n"
        "  top.clk = 0; top.rst_n = 0; top.a = 0; top.b = 0; top.c = 0; top.sh = 0;\n"
        "  top.eval(); top.clk = 1; top.eval(); top.clk = 0; top.rst_n = 1;\n"
        f"  uint64_t state = 0x{seed & 0xFFFFFFFF:08x}ULL ^ 0xd1b54a32d192ed03ULL;\n"
        "  uint64_t fnv = 1469598103934665603ULL;\n"
        f"  for (int i = 0; i < {n_vectors}; ++i) {{\n"
        "    state = state * 6364136223846793005ULL + 1442695040888963407ULL;\n"
        "    top.a = static_cast<uint16_t>((state >> 48) & 0xFFFF);\n"
        "    top.b = static_cast<uint16_t>((state >> 32) & 0xFFFF);\n"
        "    top.c = static_cast<uint16_t>((state >> 16) & 0xFFFF);\n"
        "    top.sh = static_cast<uint8_t>(state & 0xF);\n"
        "    top.clk = 0; top.eval();\n"
        "    top.clk = 1; top.eval();\n"
        f"{fnv_lines}\n"
        "  }\n"
        "  std::printf(\"%016llx\\n\", static_cast<unsigned long long>(fnv));\n"
        "  return 0;\n"
        "}\n"
    )


__all__ = [
    "SV_KEYWORDS",
    "gen_cam_priority",
    "gen_wide_onehot_mux",
    "gen_serial_carry_chain",
    "gen_age_matrix_select",
    "gen_icg_enable_cone",
    "gen_calib_alu_mix",
    "gen_five_style_family",
    "scramble_sv_sources",
    "remap_endpoint_name",
    "gen_random_sv_expr_module",
    "gen_five_style_verilator_tb",
    "gen_fuzz_verilator_tb",
]
