set -eu
cd /workspace/scratch/2ad3bf610b58
R=$PWD;base="$R/restored-h3-1227";work="$R/u4-1227";cold="$work/true1037-current-cold"
export PATH="$base/toolchain/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$cold/objects:$work/actual-fourth-cold/objects:$R/u2-restore-1227/cold-remote-verified-official-U1-and-U2/delta:$R/u1-1227/cold-official200:$(cat h3-recovery-1227/recovered-root-physical.path)"
cd "$cold"; sha256sum -c SHA256SUMS >"$work/logs/true1037-current-cold-members.log"
exec 9>>"$base/lean.lock";flock -x 9
while ! awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo;do flock -u 9;sleep 2;flock -x 9;done
m=U4TrueCurrent1037FourthRemovedPointDec27R2
{ time timeout 120 lean -j1 -M6000 -DwarningAsError=true audit/Audit.lean; } >"$work/logs/true1037-current-cold-audit.log" 2>&1
{ time timeout 150 leanchecker -v "$m"; } >"$work/logs/true1037-current-cold-K.log" 2>&1
sha256sum "objects/$m.olean" >>"$work/logs/true1037-current-cold-K.log"
