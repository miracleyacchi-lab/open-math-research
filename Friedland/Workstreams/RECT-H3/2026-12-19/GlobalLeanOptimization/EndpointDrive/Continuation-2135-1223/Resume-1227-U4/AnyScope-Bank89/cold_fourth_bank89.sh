set -eu
cd /workspace/scratch/2ad3bf610b58
R=$PWD;base="$R/restored-h3-1227";work="$R/u4-1227";U="$R/u3-1227";cold="$work/u4-bank89-cold"
export PATH="$base/toolchain/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$cold/objects:$U/cold-any89:$U/cold-bank89:$U/cold-eleven89:$work/actual-fourth-cold/objects:$R/u2-restore-1227/cold-remote-verified-official-U1-and-U2/delta:$R/u1-1227/cold-official200:$(cat h3-recovery-1227/recovered-root-physical.path)"
cd "$cold";sha256sum -c SHA256SUMS >"$work/logs/fourth-bank89-cold-members.log"
exec 9>>"$base/lean.lock";flock -x 9
while ! awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo;do flock -u 9;sleep 2;flock -x 9;done
m=U4EveryScopeOutsideOriginalAnyOwnerBank89Dec27
{ time timeout 120 lean -j1 -M6000 -DwarningAsError=true audit/Audit.lean; } >"$work/logs/fourth-bank89-cold-audit.log" 2>&1
{ time timeout 150 leanchecker -v "$m"; } >"$work/logs/fourth-bank89-cold-K.log" 2>&1
sha256sum "objects/$m.olean" >>"$work/logs/fourth-bank89-cold-K.log"
