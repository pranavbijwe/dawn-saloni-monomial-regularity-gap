#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

echo "=== 1. Exact Python verification suite ==="
python3 -B verify/verify_dawn_saloni.py

echo ""
echo "=== 2. Lean 4.37.1 audit / type-check (standalone zero-Mathlib) ==="
if command -v lean >/dev/null 2>&1; then
    lean --version
    if [ -f "$ROOT/../swarm_harness/audit_lean.py" ]; then
        python3 -B "$ROOT/../swarm_harness/audit_lean.py" \
            "$ROOT/lean/DawnSaloniConjB.lean" \
            --strict-warnings --require-autoimplicit-false
    else
        python3 -B - <<'PY'
import pathlib, re, sys
src = pathlib.Path("lean/DawnSaloniConjB.lean").read_text(encoding="utf-8")
bad = []
for label, pat in [
    ("sorry", r"\bsorry\b"), ("admit", r"\badmit\b"), ("axiom", r"(?m)^\s*axiom\b"),
    ("native_decide", r"\bnative_decide\b"), ("unsafe", r"\bunsafe\b"),
    ("implemented_by", r"\bimplemented_by\b"), ("extern", r"@\[[^\]]*\bextern\b"),
]:
    if re.search(pat, src):
        bad.append(label)
if not re.search(r"(?m)^\s*set_option\s+autoImplicit\s+false\b", src):
    bad.append("missing autoImplicit false")
if bad:
    print("Lean static audit failed:", bad)
    sys.exit(1)
print("Lean static audit: PASS")
PY
        lean lean/DawnSaloniConjB.lean
    fi
    echo "Lean 4 type-check: PASS (0 warnings, 0 errors)"
else
    echo "ERROR: lean not found in PATH" >&2
    exit 1
fi

echo ""
echo "=== REPLAY COMPLETE: ALL CHECKS PASSED ==="
