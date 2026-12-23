import sys

def extract_report_blocks(filename):
    """Capture the terminal report block from a saved estimator stdout: lines
    from the first 'Path #1 -- Total:' through the 'Summary: ... paths
    reported' line, rstrip'd, with the nondeterministic [PROFILE]/TOTAL timing
    lines dropped. Returns list[str] ([] when no report is present -- the
    caller treats that as FAIL, never as a vacuous match)."""
    report_lines = []
    in_report = False

    with open(filename, "r") as f:
        for line in f:
            if "Path #1 -- Total:" in line:
                in_report = True

            if in_report:
                # Normalize spaces and remove trailing whitespaces
                cleaned = line.rstrip()
                # Skip any dynamically computed run-time elapsed labels if any
                if "[PROFILE] Report generation:" in cleaned or "TOTAL:" in cleaned:
                    continue
                report_lines.append(cleaned)

            if "Summary:" in line and "paths reported" in line:
                # Summary is the last report line -- stop capturing so trailing
                # log lines can never leak into the byte-compare
                break

    return report_lines

def main():
    """Line-for-line byte comparison of two captured terminal reports (gold vs
    test): exits 0 only on exact equality; empty blocks and length mismatches
    FAIL loudly with the first differing/extra line. NOTE: unit-literal
    ('FO4' vs 'LD') differences are real differences here -- when comparing
    across the Wave-1 rename boundary, normalize both sides first (unit-token
    map + disclaimer-line strip, see RENAME_PLAN sec.2.5)."""
    gold_file = sys.argv[1] if len(sys.argv) > 1 else "baseline_stdout.txt"
    test_file = sys.argv[2] if len(sys.argv) > 2 else "test_stdout.txt"

    gold = extract_report_blocks(gold_file)
    test = extract_report_blocks(test_file)

    print(f"Gold report block size: {len(gold)} lines. ({gold_file})")
    print(f"Test report block size: {len(test)} lines. ({test_file})")

    if not gold or not test:
        print("FAIL: empty report block (no 'Path #1 -- Total:' line found) -- "
              "an empty report must never PASS golden verification.")
        sys.exit(1)

    if len(gold) != len(test):
        print(f"Mismatch in line counts of report blocks: Gold has {len(gold)} lines, Test has {len(test)} lines.")
        # Find first mismatch
        for idx, (g, t) in enumerate(zip(gold, test)):
            if g != t:
                print(f"First mismatch at line {idx+1}:\nGold: {g!r}\nTest: {t!r}")
                sys.exit(1)
        # Common prefix is identical -- show the first extra line
        if len(gold) > len(test):
            print(f"Gold extra line {len(test)+1}:\n{gold[len(test)]!r}")
        else:
            print(f"Test extra line {len(gold)+1}:\n{test[len(gold)]!r}")
        sys.exit(1)

    for idx, (g, t) in enumerate(zip(gold, test)):
        if g != t:
            print(f"Mismatch at line {idx+1}:\nGold: {g!r}\nTest: {t!r}")
            sys.exit(1)

    print("SUCCESS: Path timing reports are exactly identical! Verification PASS!")
    sys.exit(0)

if __name__ == "__main__":
    main()
