set -eu
cd /workspace/scratch/2ad3bf610b58
R=$PWD;base="$R/restored-h3-1227";work="$R/u4-1227";U="$R/u3-1227";d="$work/candidate5157-final-cold"
m=U4TrueCurrent5157PerfectBank89RemovedFourthPointDec27R3
export PATH="$base/toolchain/lean-4.33.1-linux/bin:$PATH"
# Final point is recreated byte-for-byte using separately fetched parents;
# no older root or proof objects are rebuilt. Output dir is present for K.
export LEAN_PATH="$d/regenerated:$d/objects:$work/candidate5157-trueW-cold/objects:$work/candidate5157-true132-cold/objects:$work/candidate5157-trueG-cold/objects:$work/grouped132-free4-cold/objects:$work/true1037-current-cold/objects:$work/actual-fourth-cold/objects:$work/u4-bank89-cold/objects:$work/quad-bridge-cold/objects:$work/external-upper-cold/objects:$R/u2-restore-1227/cold-quota-on-physical-Bank89:$U/cold-any89:$U/cold-bank89:$U/cold-eleven89:$R/u2-restore-1227/cold-remote-verified-official-U1-and-U2/delta:$R/u1-1227/cold-official200:$(cat h3-recovery-1227/recovered-root-physical.path)"
cd "$d";sha256sum -c SHA256SUMS >"$work/logs/actual5157-cold-members.log"
mkdir -p regenerated
exec 9>>"$base/lean.lock";flock -x 9
while ! awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo;do flock -u 9;sleep 2;flock -x 9;done
{ time timeout 120 lean -j1 -M6000 -DwarningAsError=true -o "regenerated/$m.olean" "sources/$m.lean";} >"$work/logs/actual5157-cold-strict.log" 2>&1
cmp "regenerated/$m.olean" "objects/$m.olean"
{ time timeout 120 lean -j1 -M6000 -DwarningAsError=true audit/Audit.lean; } >"$work/logs/actual5157-cold-audit.log" 2>&1
{ time timeout 150 leanchecker -v "$m"; } >"$work/logs/actual5157-cold-K.log" 2>&1
sha256sum "regenerated/$m.olean" "objects/$m.olean" >>"$work/logs/actual5157-cold-K.log"
