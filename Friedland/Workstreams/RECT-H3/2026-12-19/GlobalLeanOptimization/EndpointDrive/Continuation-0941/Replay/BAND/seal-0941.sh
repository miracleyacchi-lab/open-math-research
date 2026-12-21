#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p BAND-0941-verified
mods=(BandLiteralSliceBinding0941 BandWindow1LiteralSliceData0941 BandWindow0To1LiteralSliceConsume0941 BandWindow1Slice3SparseRow11_0941 BandWindow1Slice4SparseRow11_0941 BandWindow0SparseCW11Cols4To60941 BandWindow0SparseCW11Cols7To90941 BandWindow0SparseCW11Cols11To130941 BandWindow0SparseCW11Cols14To160941 BandWindow0SparseCW11Cols17To190941 BandWindow0SparseCW11Cols21To230941 BandWindow0SparseCW11Cols24To260941 BandWindow0SparseCW11Cols27To290941 BandWindow0SparseCW11Full0941)
> BAND-0941-verified/REPLAY-ORDER.txt
for m in "${mods[@]}"; do
  if test -s "$m.kernel" && grep -q "replaying $m" "$m.kernel" && test -f "$m.olean" &&
    ! grep -qiE "sorryAx|error:" "$m.strict" "$m.kernel"; then
    cp "$m.lean" "$m.strict" "$m.kernel" BAND-0941-verified/
    echo "$m" >> BAND-0941-verified/REPLAY-ORDER.txt
  fi
done
cat > BAND-0941-verified/DEPENDENCIES.tsv <<'EOS'
item	pinned_value
baseline	7d2255bbc82ecc4853700cc51072b3ee53edcdd3
Lean	leanprover/lean4:v4.33.1
Mathlib	0df444a360eaa60ab8c11dca51a86af692955474
0925_verified_archive	5586430c28f83567d9393038e614357a0d817ca601f50dc28aa73092912de4c0
BandWindow0To1ActualChain0925R2.lean	7341a7da81cdad7ae5c782ef43734bd9b2643442ec6ad818d06b3cb601e3f546
BandWindow0SparseCW11Four0925.lean	654bae639969dc3d660f264dd60ca341316308b86a8d77076c7e6a5c24d6194a
BandWindow0PhysicalSparseTailCore0916.lean	7ee95dec6c849da17cc844137edf44049ccaf4a10149802f94daf44ebbf1478b
raw_pilot_exact_nullspaces_json	61a51877c3c5044b113afab1ef8a128b47b6307c4690d810121f040d34015a32
raw_pilot_trace	f9e980605de695d7374f112b6cc6305077945cc895f4540a0d6794a52021641a
EOS
cat > BAND-0941-verified/REPLAY.md <<'EOS'
Source and success logs for only the modules in REPLAY-ORDER. Use the pinned Mathlib and accepted predecessor OLean modules in LEAN_PATH; strict Lean -j1 -M3350 -DwarningAsError=true, then independent leanchecker -v. Retain shared resource gate (MemAvailable >=4450000 KiB and 150 s lock wait). Do not replay verified old modules. All new theorems have only the standard axioms; the SliceData module introduces the fixed matrices only.

Columns accepted in this round are exactly the intervals listed by the actual CW sources in REPLAY-ORDER. The prior fixed physical A row11 scope was columns 0–3,10,20. The full-row theorem, if present, combines only these disjoint certificates. The literal slice proofs use the original pair coordinates and saved slice 3/4 data, not replacement frames. The chain still assumes physical A matching and pair and slice kernel reconstruction. No full endpoint, official exclusion, or submission is implied.
EOS
(cd BAND-0941-verified; sha256sum *.lean *.strict *.kernel REPLAY* DEPENDENCIES.tsv > SHA256SUMS; sha256sum -c SHA256SUMS >/dev/null)
tar -czf BAND-0941-verified.tar.gz BAND-0941-verified
sha256sum BAND-0941-verified.tar.gz
cat BAND-0941-verified/REPLAY-ORDER.txt
