#!/usr/bin/env bash
# Run from a new working directory. No remote writes, no changed resource constraints.
set -euo pipefail
ROOT=$(pwd); D=$ROOT/h3-recovery-1630; mkdir -p "$D/toolchain" "$D/mathlib"; 
if [ ! -x "$D/toolchain/lean-4.33.1-linux/bin/lean" ]; then
 curl -fLsS --retry 2 'https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst' -o "$D/toolchain/lean.tar.zst"
 tar --use-compress-program=unzstd -xf "$D/toolchain/lean.tar.zst" -C "$D/toolchain"
fi
BIN=$D/toolchain/lean-4.33.1-linux/bin; "$BIN/lean" --version | grep 'version 4.33.1,'
if [ ! -f "$D/mathlib/lake-manifest.json" ]; then
 curl -fLsS --retry 2 'https://codeload.github.com/leanprover-community/mathlib4/tar.gz/0df444a360eaa60ab8c11dca51a86af692955474' -o "$D/mathlib-src.tar.gz"
 tar xzf "$D/mathlib-src.tar.gz" --strip-components=1 -C "$D/mathlib"
fi
export PATH="$BIN:$PATH" MATHLIB_CACHE_DIR="$D/mathlib-cache"
mkdir -p "$ROOT/h3-toolchain-0330"
if [ ! -e "$ROOT/h3-toolchain-0330/lean-4.33.1-linux" ]; then ln -s "$D/toolchain/lean-4.33.1-linux" "$ROOT/h3-toolchain-0330/lean-4.33.1-linux"; fi
if [ ! -e "$ROOT/h3-toolchain-0330/mathlib4" ]; then ln -s "$D/mathlib" "$ROOT/h3-toolchain-0330/mathlib4"; fi
# manifests/targets must be retrieved from fixed P50 archive or new Operations before running.
(cd "$D/mathlib"; lake exe cache get $(cat "$D/cache-targets.txt") Mathlib.Algebra.CharZero.Infinite Mathlib.Analysis.Complex.Polynomial.Basic)
# Exact SHA comparison remains mandatory; package caches are retrieval, not acceptance.
python - "$ROOT" <<'PY'
import csv,hashlib,pathlib,sys,collections
R=pathlib.Path(sys.argv[1]); P=R/'h3-recovery-1630/P50/contents/h3-root-1140/FiveM18Fresh';
for f in ['ACTUAL-FINAL-CLOSURE.tsv','ACTUAL-FINAL-COMPANIONS.tsv']:
 c=collections.Counter(); bad=[]
 for a in csv.DictReader((P/f).open(),delimiter='\t'):
  if not a['provider'].startswith('h3-toolchain-0330/'):continue
  p=R/a['provider']; good=p.is_file() and hashlib.sha256(p.read_bytes()).hexdigest()==a['sha256'];c['exact' if good else 'missing/mismatch']+=1
  if not good:bad.append(a['module'])
 print(f,c,bad[:20]); assert not bad
PY
