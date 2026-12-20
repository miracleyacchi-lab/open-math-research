#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
run() {
 local m=$1
 if [[ -s h3-band-window0/obj/$m.olean ]] && grep -qx "replaying $m" "h3-band-window0/log/$m.kernel" 2>/dev/null; then return; fi
 bash h3-band-window0/replay.sh "$m"
}
# Only advance the full queue after Row20 column0 strict and independent pilot.
[[ -s h3-band-window0/obj/BandWindow0Row20AnLeftScalar0.olean ]]
grep -qx 'replaying BandWindow0Row20AnLeftScalar0' h3-band-window0/log/BandWindow0Row20AnLeftScalar0.kernel
python h3-band-window0/emit_an_5chunks.py full
for i in {20..23}; do
 for j in {0..5}; do
  for b in {0..5}; do run BandWindow0Row${i}AnChunk$j$b; done
  if (( j<3 )); then x=Left; b=$j; else x=Right; b=$((j-3)); fi
  run BandWindow0Row${i}An${x}Scalar$b
 done
 for x in AnLeft AnRight AnMerge LaLeft LaRight01 LaRight23 LaRight4 LaRightMerge CornerMerge; do run BandWindow0Row$i$x; done
done
run BandWindow0ANLiteral
run BandWindow0KernelViaCorner
