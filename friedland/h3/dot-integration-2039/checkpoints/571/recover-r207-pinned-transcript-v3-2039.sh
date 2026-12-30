#!/usr/bin/env bash
# SOURCE ONLY. Separate explicit parent approval must precede invocation.
# Only fixed P.4 key r207, j=1 seed=1 p=1000003; no other key or retry.
set -euo pipefail
[ "${H3_R207_TRANSCRIPT_APPROVED:-}" = 1 ] && [ "$#" = 0 ] || { echo 'EXPLICIT SINGLE KEY r207 APPROVAL REQUIRED';exit 20; }
W=/workspace/scratch/2ad3bf610b58/h3-dot-fa-lead
B="$W/../h3-dot-base-recovery/base"
OLD="$W/../h3-dot-parent-restores/H3_V24_Direct1146/numeric"
cd "$W"
sha256sum -c <<SUMS
91a9cdf670cde3c7af956addea421c1844295152a4039ff2a5bd0a0c5b74a0aa  FAR5OriginalTwoRowCertificateExtractV32039.cpp
c51a688fc68b0a24f5eb4c350638b5328f850eeab3efd559a26fd18055831f2a  FAR5OriginalTwoRowIndependentReplayV22039.py
786e66283a4e056daf832f70ff8357bc6cdc0aef5854fef35bb4fde2e1412ab7  $B/prev/papers/V24.tex
b75ac7f4d39253d3673a82ffb1bd6e2028fd0b27b3a4271f2c02af41ae0410ed  $OLD/r5.cpp
5d1eb738637aea23d15c7152b47417ed368a0701a6c728e9e0d3c062bb887199  $OLD/r5.csv
SUMS
(
flock -n -x 9 || { echo LOCK_BUSY;exit 21; }
deadline=$(( $(date +%s)+60 ))
remaining(){ local sec=$((deadline-$(date +%s))); ((sec>0)) || return 1; echo "$sec"; }
gate(){
  awk '/MemAvailable/{if($2<7500000)exit 1}' /proc/meminfo
  test "$(df -Pk . | awk 'NR==2 {print $4}')" -ge 1677722
}
gate
out=R5-r207-PinnedTranscriptV3-2039
mkdir "$out" # fail rather than overwrite prior attempt
sha256sum FAR5OriginalTwoRowCertificateExtractV32039.cpp FAR5OriginalTwoRowIndependentReplayV22039.py "$B/prev/papers/V24.tex" "$OLD/r5.cpp" "$OLD/r5.csv" > "$out/source.sha256"
export H3_R5_EXTRACT_APPROVED=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
/usr/bin/time -v -o "$out/compile.stats" timeout "$(remaining)s" g++ -std=c++17 -O2 -Wall -Wextra FAR5OriginalTwoRowCertificateExtractV32039.cpp -o "$out/extract" > "$out/compile.log" 2>&1
gate
# Fail closed if old conditions mismatch, never other key or seed.
if /usr/bin/time -v -o "$out/extract.stats" timeout "$(remaining)s" "$out/extract" r207 > "$out/certificate.partial.json" 2>"$out/extract.log";then
  mv "$out/certificate.partial.json" "$out/certificate.json"
else
  cat "$out/extract.log";exit 1
fi
gate
/usr/bin/time -v -o "$out/replay.stats" timeout "$(remaining)s" python FAR5OriginalTwoRowIndependentReplayV22039.py r207 "$out/certificate.json" > "$out/replay.json" 2>"$out/replay.log"
# This is only original pinned witness transcript recovery and product replay.
# Not a Lean check, not Part/GridSpan, not a true membership determination.
(cd "$out";sha256sum source.sha256 compile.log compile.stats extract extract.log extract.stats certificate.json replay.json replay.log replay.stats > SHA256SUMS)
echo 'PINNED r207 TRANSCRIPT/PRODUCT REPLAY ONLY SUCCESS; NO LEAN RANK CLAIM'
) 9> "$W/../h3-dot-lean.lock"
