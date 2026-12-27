set -eu
cd /workspace/scratch/2ad3bf610b58
R=$PWD;base="$R/restored-h3-1227";work="$R/u4-1227";F="$R/finite-high-1227/fc16";U="$R/h3-recovery-1227/u5-port-join/low192";D="$work/external-narrow-minimal"
export PATH="$base/toolchain/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$D:$F/three-real-FC-ports-v9/objects:$F/physical-bank-v7-constructor-values/objects:$F/authenticated-elaboration-v3/objects:$F/replay-main-v2/objects:$U/source-metadata:$U/cached-physical:$U:$(cat h3-recovery-1227/recovered-root-physical.path)"
cd "$D"
for m in U4OriginalNarrowPhysicalConstantsDec27 U4OriginalNarrowSameFrameDec27 U4OriginalNarrowActualFourBankDec27 U4OriginalNarrowWholeFrameGridDec27;do
 exec 9>>"$base/lean.lock";flock -x 9
 while ! awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo;do flock -u 9;sleep 2;flock -x 9;done
 { time timeout 120 lean -j1 -M6000 -DwarningAsError=true -o "$m.olean" "$m.lean"; } >"$work/logs/$m.strict.log" 2>&1
 { time timeout 150 leanchecker -v "$m"; } >"$work/logs/$m.K.log" 2>&1
 sha256sum "$m.olean" >>"$work/logs/$m.K.log"
 flock -u 9;exec 9>&-
done
