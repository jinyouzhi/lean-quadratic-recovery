#!/usr/bin/env bash
# Run the separate integer search, the exact rational decoder tests, then Lean.
set -euo pipefail
umask 077
cd "$(dirname "$0")"
if (( $# )); then
    echo 'Usage: PYTHON=python3 OW_JOBS=2 ./check.sh' >&2
    exit 2
fi
mkdir -p .build
run=$(mktemp -d .build/verify.XXXXXXXX)
printf 'Log directory %s\n' "$run"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
py="${PYTHON:-python3}"
for prime in 1000003 1000000007; do
    "$py" verify.py "$prime" | tee "$run/$prime.log"
    cmp "tests/expected-$prime.txt" "$run/$prime.log"
done
"$py" tests/test_decode.py -v 2>&1 | tee "$run/decoder.log"
"$py" scripts/check.py | tee "$run/lean.log"
out=$(awk '/^Logs and local artifacts /{print $NF}' "$run/lean.log")
[[ $out == .build/check-* ]]
cmp lean-audit.txt "$out/tests/Audit.log"
"$py" - "$out/result.json" <<'PY'
import json
from pathlib import Path
import sys
reference, fresh = (json.loads(Path(f).read_text()) for f in ("docs/verification.json", sys.argv[1]))
for key in ("build_inputs_sha256", "lean_commit", "mathlib", "modules", "vendor",
            "test_files", "axiom_reports", "allowed_axioms"):
    if reference[key] != fresh[key]:
        raise SystemExit("Mismatch in " + key)
print("Reproduced both integer checks, decoder tests, pinned Lean sources and axiom reports.")
PY
