#!/usr/bin/env bash
# Full audit with a fresh build. Argument can be absolute or relative to the caller.
set -euo pipefail
base="$(cd "$(dirname "$0")" && pwd)"
M="$(cd "${1:?Usage: bash replay.sh /path/to/mathlib4}" && pwd)"
cd "$base"
export PYTHONUTF8=1
python3 verify.py --hash-only
# compile.sh always creates a new private output folder. No saved project objects are read.
source "$base/compile.sh" "$M"
cd "$base"
python3 audit31.py "$work" | tee "$work/logs/audit.txt"
python3 verify.py --compare "$work"
echo "Full verification passed. Output in $work"
