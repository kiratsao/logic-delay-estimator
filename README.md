# Logic Delay Estimator (LDE)

A fast, pre-synthesis SystemVerilog logic-depth estimator built on `pyslang`. It parses SystemVerilog RTL, elaborates the design hierarchy, and ranks the worst combinational paths for a target module.

## Units Caveat

LDE reports **pre-synthesis logic-delay estimates** calibrated in FO4 units (comb delay plus split FF overhead: `2.0` launch at flop Q, `1.5` setup at flop D). It does **not** model fanout loading, wire delay, or placement, and is not comparable to post-synthesis timing sign-off reports.

## Setup

- Python `3.12` (tested on CPython 3.11 / 3.12)
- **`pyslang==11.0.0`** (strictly pinned; AST kind strings and delay outputs depend on this version)

```bash
python3 -m pip install -r requirements.txt
```

## Usage

Run from the directory where your filelist's relative paths resolve:

```bash
python3 src/lde.py --top <module> --terminal-only --max-paths 50 -f <design.f>
```

Direct SystemVerilog files are also supported without `-f`:

```bash
python3 src/lde.py --top <module> --terminal-only <file1.sv> <file2.sv>
```

### Common Options

- `--top <module>`: Top-level module name to analyze (required).
- `-f <filelist>`: Source filelist; relative paths resolve from CWD (repeatable).
- `--hier "<instance.path>"`: Restrict analysis to a specific instance below `--top` with its real bound parameters (quote paths containing brackets).
- `--terminal-only`: Report only terminal endpoints (registers and primary outputs).
- `--max-paths <N>`: Maximum number of ranked paths to print.
- `--endpoint "<glob>"`: Filter endpoints by glob pattern (repeatable).
- `--report-dir <dir>`: Directory to write auto-saved `lde_<top>_<timestamp>.rpt` reports (default: CWD).
- `--no-report`: Skip writing a `.rpt` file.

## Repository Layout

```text
.
|-- .agents/environment.json  # Idempotent environment setup command
|-- docs/HASHES.txt           # SHA-256 checksums for all 8 files in src/
|-- requirements.txt          # Strictly pinned pyslang==11.0.0
`-- src/
    |-- lde.py                # Entry point
    |-- cli.py                # CLI parsing, elaboration, report generation
    |-- ast_extract.py        # AST extraction and signal/declaration analysis
    |-- delay_calc.py         # Logic-delay calculation and path ranking
    |-- fo4_state.py          # Shared analysis state and diagnostics
    |-- hierarchy.py          # Hierarchy traversal and width resolution
    |-- utils.py              # AST/name helpers and stage formatting
    `-- compare_outputs.py    # Report-block comparator
```

## Source Integrity

`docs/HASHES.txt` pins the full 64-character SHA-256 digest of every file in `src/`. Every generated `.rpt` header verifies running sources against it. To check manually:

```bash
cd src && sha256sum -c ../docs/HASHES.txt
```

Whenever any file in `src/` changes, regenerate `docs/HASHES.txt` with:

```bash
python3 - <<'PY'
import hashlib, os
src = "src"
lines = []
for name in sorted(f for f in os.listdir(src) if f.endswith(".py")):
    with open(os.path.join(src, name), "rb") as fh:
        lines.append(f"{hashlib.sha256(fh.read()).hexdigest()}  {name}\n")
with open("docs/HASHES.txt", "w", encoding="utf-8") as fh:
    fh.writelines(lines)
PY
```
