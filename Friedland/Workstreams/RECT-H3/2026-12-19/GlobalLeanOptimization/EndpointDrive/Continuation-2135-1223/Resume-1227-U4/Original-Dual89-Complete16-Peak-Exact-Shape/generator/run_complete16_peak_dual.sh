set -eu
cd /workspace/scratch/2ad3bf610b58
R=$PWD; base="$R/restored-h3-1227"; work="$R/u4-1227"; F="$R/finite-high-1227/fc16"
m=U4FourthExactOutsideOriginalComplete16PeakAndDualDec27
test -f "$F/complete16-by-proven32-v17/logs/OriginalComplete16AllAxesViaActual32AndTheTwoRemainingPhysicalColumnBranchesDec27.accepted"
# Shared original physical source layers followed by the existing exact root.
export PATH="$base/toolchain/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$work/selected:$work/dual89-r2-cold/objects:$F/peak-two-real-remote-sources-physical-v14:$(cat "$F/cold-complete16-and-actual-universal-FC-dec27/physical.path"):$(cat "$work/official3087145c.physical.path")"
cd "$work/selected"
exec 9>>"$base/lean.lock"; flock -x 9
while ! awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo; do flock -u 9;sleep 2;flock -x 9;done
{ time timeout 120 lean -j1 -M6000 -DwarningAsError=true -o "$m.olean" "$m.lean"; } >"$work/logs/$m.strict.log" 2>&1
{ time timeout 150 leanchecker -v "$m"; } >"$work/logs/$m.K.log" 2>&1
sha256sum "$m.olean" >>"$work/logs/$m.K.log"
