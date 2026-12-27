#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(dirname "$0")"
python3 -m scripts.search32
python3 design32.py --check
python3 -m unittest discover -s tests -v
python3 scripts/check.py --jobs "${TRI_JOBS:-2}" --compare
