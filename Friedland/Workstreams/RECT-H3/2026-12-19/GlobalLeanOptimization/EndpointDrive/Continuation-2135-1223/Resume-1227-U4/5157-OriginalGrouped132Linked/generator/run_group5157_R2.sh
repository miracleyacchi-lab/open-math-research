set -eu
cd /workspace/scratch/2ad3bf610b58
R=$PWD;base="$R/restored-h3-1227";work="$R/u4-1227"
export PATH="$base/toolchain/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$work/grouped132-free4-cold/objects:$work/selected:$work/true1037-current-cold/objects:$work/actual-fourth-cold/objects:$R/u2-restore-1227/cold-remote-verified-official-U1-and-U2/delta:$R/u1-1227/cold-official200:$(cat h3-recovery-1227/recovered-root-physical.path)"
cd "$work/selected"
m=U4OriginalGrouped132At5157HardPerfectBankViaLinkedThresholdCountsDec27R2
exec 9>>"$base/lean.lock";flock -x 9
while ! awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo;do flock -u 9;sleep 2;flock -x 9;done
{ time timeout 120 lean -j1 -M6000 -DwarningAsError=true -o "$m.olean" "$m.lean"; } >"$work/logs/$m.strict.log" 2>&1
{ time timeout 150 leanchecker -v "$m"; } >"$work/logs/$m.K.log" 2>&1
sha256sum "$m.olean" >>"$work/logs/$m.K.log"
