#!/usr/bin/env bash
# Use an installed Lean toolchain and a populated mathlib checkout/cache.
set -euo pipefail
base="$(cd "$(dirname "$0")" && pwd)"
M="$(cd "${1:?Usage: bash compile.sh /path/to/mathlib4}" && pwd)"
cd "$base"
expected=58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
if [[ ! -d "$M/.lake/build/lib/lean/Mathlib" ]]; then
  echo "Populate the pinned mathlib4 cache first. See README.md." >&2
  exit 1
fi
cmp lean-toolchain "$M/lean-toolchain"
cmp mathlib-manifest.json "$M/lake-manifest.json"
if [[ -e "$M/.git" ]]; then
  test "$(git -C "$M" rev-parse HEAD)" = "$expected"
fi
work="$(mktemp -d "$base/replay.XXXXXXXX")"
echo "Fresh output in $work"
mkdir "$work/logs"
python3 - "$work" "$M" <<'PY'
from pathlib import Path
from hashlib import sha256
import csv,sys,shutil,collections
work=Path(sys.argv[1])
with (work/'logs/sources.txt').open('w') as f:
    for row in Path('sources.sha256').read_text().splitlines():
        h,p=row.split('  ',1)
        if sha256(Path(p).read_bytes()).hexdigest()!=h:
            raise SystemExit('SHA-256 mismatch for '+p)
        if p.endswith('.lean'): shutil.copyfile(p,work/p)
        print(p,h,'OK',file=f)
roots=Path(sys.argv[2])
counts=collections.Counter()
with open('upstream-sources.tsv') as src:
    for row in csv.DictReader(src,delimiter='\t'):
        k=row['package']
        base=roots if k=='mathlib' else roots/'.lake/packages'/k
        p=base/row['file']
        if sha256(p.read_bytes()).hexdigest()!=row['sha256']:
            raise SystemExit('Unexpected external source '+str(p))
        counts[k]+=1
with open('upstream.tsv') as src,open(work/'logs/upstream.txt','w') as out:
    for row in csv.DictReader(src,delimiter='\t'):
        k=row['package']
        if counts[k]!=int(row['lean_files']): raise SystemExit('incomplete '+k)
        print(k,row['revision'],counts[k],'Lean files verified',file=out)
if any(work.glob('*.olean*')): raise SystemExit('nonempty output')
PY
cd "$work"
export LEAN_PATH="$work:$M/.lake/build/lib/lean" LEAN_SRC_PATH="$M"
for package in Cli LeanSearchClient Qq aesop batteries importGraph plausible proofwidgets; do
  p="$M/.lake/packages/$package"
  [[ -d "$p/.lake/build/lib/lean" ]] || continue
  export LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"
  export LEAN_SRC_PATH="$LEAN_SRC_PATH:$p"
done
export LEAN_NUM_THREADS=4
if [[ ! -e "$M/.lake/build/lib/lean/Mathlib/Data/Sym/Card.olean" ]]; then
  echo "Missing Mathlib.Data.Sym.Card from the pinned build." >&2
  exit 1
fi
lean --version | tee logs/build.txt
grep -Fq 'version 4.37.1,' logs/build.txt
grep -Fq '6be762c4573d467cf3159beda61a8e74cc269a36' logs/build.txt
echo 'Kernel replay' >logs/replay.txt
compile_replay_module() {
  local mod="$1"
  local start=$SECONDS
  if ! lean -DwarningAsError=true -o "$mod.olean" "$mod.lean" >"logs/$mod.build" 2>&1; then
    cat "logs/$mod.build"; exit 1
  fi
  if grep -E 'warning:|error:' "logs/$mod.build"; then exit 1; fi
  echo "$mod compiled in $((SECONDS-start))s, 0 warnings" |tee -a logs/build.txt
  start=$SECONDS
  if ! LEAN_NUM_THREADS=1 leanchecker --verbose "$mod" >"logs/$mod.replay" 2>&1; then
    cat "logs/$mod.replay"; exit 1
  fi
  grep -Fq "replaying $mod" "logs/$mod.replay"
  echo "$mod replay OK in $((SECONDS-start))s" |tee -a logs/replay.txt
}
for i in 01 02 03 04 05 06 07 08 10 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31; do
  compile_replay_module "IsingGraphBalls_B$i"
done
for i in 21 22 23 24 25 26 27 28 29 30 31; do
  compile_replay_module "Integration$i"
done
lean -DwarningAsError=true Inventory31.lean >logs/Inventory31.log 2>&1 || {
  cat logs/Inventory31.log; exit 1
}
cat logs/Inventory31.log
echo "Build, kernel replay and inventory passed. Output in $work"
