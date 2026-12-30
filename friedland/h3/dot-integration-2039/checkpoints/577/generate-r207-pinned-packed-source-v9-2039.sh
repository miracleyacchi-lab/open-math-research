#!/usr/bin/env bash
# SOURCE ONLY: after accepted pinned transcript recovery, emit proof data
# and literal Lean source. No rank search or Lean-check of generated source.
set -euo pipefail
[ "${H3_R207_PACKED_SOURCE_APPROVED:-}" = 1 ] && [ "$#" = 0 ] || { echo 'EXPLICIT r207 PACKED SOURCE APPROVAL REQUIRED';exit 20; }
W=/workspace/scratch/2ad3bf610b58/h3-dot-fa-lead
cd "$W"
B="$W/../h3-dot-base-recovery/base"
in=R5-r207-PinnedTranscriptV4-2039
test -s "$in/SHA256SUMS"
(cd "$in";sha256sum -c SHA256SUMS)
sha256sum -c <<SUMS
2adc00e38c3b8e4508e79a5f07d9939efb3fde8f5553e3107701136ca917ce66  FAR5PackedCertificateDataSourceV72039.py
c51a688fc68b0a24f5eb4c350638b5328f850eeab3efd559a26fd18055831f2a  FAR5OriginalTwoRowIndependentReplayV22039.py
69270506a9f5bd0516f348d3bee9535431ad93e0fdb51f51bc278ce97ce00a3c  FAR5ActualLiteralAssemblySourceV22039.py
4691a2ae04f1012e5bd4b09dfef0050445378d76db4efe0c2e6fddf46ae9cdca  FAR5ActualLiteralPeriodsSourceV22039.py
b798ef1b813fa5f351f7195419df2a49034852cb9860b93fd64e01aa73d3f2de  $B/v/time65.py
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
export H3_R5_EXTRACT_APPROVED=1 H3_R207_ASSEMBLY_SOURCE_APPROVED=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
out=R5-r207-PackedDataSourceV7-2039
src=R5-r207-PhysicalReadsSource-2039
per=R5-r207-PeriodsSource-2039
for f in "$out" "$src" "$per";do test ! -e "$f";done
python "$B/v/time65.py" R5-r207-PackedDataSourceV7-2039.stats timeout "$(remaining)s" python FAR5PackedCertificateDataSourceV72039.py r207 "$in/certificate.json" "$out"
gate
python "$B/v/time65.py" R5-r207-PhysicalReadsSource-2039.stats timeout "$(remaining)s" python FAR5ActualLiteralAssemblySourceV22039.py "$out" "$src"
gate
python "$B/v/time65.py" R5-r207-PeriodsSource-2039.stats timeout "$(remaining)s" python FAR5ActualLiteralPeriodsSourceV22039.py "$out" "$per"
for f in "$out" "$src" "$per";do (cd "$f";sha256sum -- * > SHA256SUMS);done
echo 'PINNED r207 PACKED/SOURCE ONLY; ALL LEAN OBLIGATIONS REMAIN'
) 9> "$W/../h3-dot-lean.lock"
