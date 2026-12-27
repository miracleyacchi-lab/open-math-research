set -eu
cd /workspace/scratch/2ad3bf610b58
R=$PWD;base="$R/restored-h3-1227";work="$R/u4-1227";F="$R/finite-high-1227/fc16";d="$work/fourth-exact-dual-central16-peak-cold"
m=U4FourthExactOutsideOriginalComplete16PeakAndDualDec27
export PATH="$base/toolchain/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$work/dual89-r2-cold/objects:$F/peak-two-real-remote-sources-physical-v14:$(cat "$F/cold-complete16-and-actual-universal-FC-dec27/physical.path"):$(cat "$work/official3087145c.physical.path")"
cd "$d";sha256sum -c SHA256SUMS >"$work/logs/fourth-dual-central16-peak-cold-members.log"
mkdir -p regenerated;cp "sources/$m.lean" regenerated/;cd regenerated
exec 9>>"$base/lean.lock";flock -x 9
while ! awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo;do flock -u 9;sleep 2;flock -x 9;done
{ time timeout 120 lean -j1 -M6000 -DwarningAsError=true -o "$m.olean" "$m.lean"; } >"$work/logs/fourth-dual-central16-peak-cold.strict.log" 2>&1
cmp "$m.olean" "../objects/$m.olean"
export LEAN_PATH="$PWD:$LEAN_PATH"
{ time timeout 120 lean -j1 -M6000 -DwarningAsError=true ../audit/Audit.lean; } >"$work/logs/fourth-dual-central16-peak-cold.audit.log" 2>&1
{ time timeout 150 leanchecker -v "$m"; } >"$work/logs/fourth-dual-central16-peak-cold.K.log" 2>&1
sha256sum "$m.olean" "../objects/$m.olean" >>"$work/logs/fourth-dual-central16-peak-cold.K.log"
