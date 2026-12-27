set -eu
cd /workspace/scratch/2ad3bf610b58
R=$PWD;base="$R/restored-h3-1227";work="$R/u4-1227";U="$R/h3-recovery-1227/u5-port-join/low192";F="$R/finite-high-1227/fc16";D="$work/external-midwidth-minimal"
export PATH="$base/toolchain/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$D:$U/source-metadata:$U/cached-physical:$U:$(cat "$F/cold-complete16-and-actual-universal-FC-dec27/physical.path"):$(cat h3-recovery-1227/recovered-root-physical.path)"
cd "$D"
# Original physical order. Every step is checked against the same fixed parents.
# Do not repeat any accepted exact object. If a step fails, repair the smallest source.
for m in U4Seats100OriginalPacketsAndSizesDec27 U4Seats100OriginalDonorsAndAuthenticDec27 U4Seats100OriginalPhysicalGridDec27 U4OriginalCut100PhysicalDec27 U4OriginalMidFourAllWidthDec27 U4OriginalInitialFourWholeGridDec27 U4MiddleTwoOriginalArithmeticDec27 U4MiddleTwoOriginalWholeGridDec27;do
 if test -f "$m.olean" && grep -q "$m.olean" "$work/logs/$m.K.log" 2>/dev/null; then continue;fi
 exec 9>>"$base/lean.lock";flock -x 9
 while ! awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo;do flock -u 9;sleep 2;flock -x 9;done
 { time timeout 120 lean -j1 -M6000 -DwarningAsError=true -o "$m.olean" "$m.lean"; } >"$work/logs/$m.strict.log" 2>&1
 { time timeout 150 leanchecker -v "$m"; } >"$work/logs/$m.K.log" 2>&1
 sha256sum "$m.olean" >>"$work/logs/$m.K.log"
 flock -u 9;exec 9>&-
done
