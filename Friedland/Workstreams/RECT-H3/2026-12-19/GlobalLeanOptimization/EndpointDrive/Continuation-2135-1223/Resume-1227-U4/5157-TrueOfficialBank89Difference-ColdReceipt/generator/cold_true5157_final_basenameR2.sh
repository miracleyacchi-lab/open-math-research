set -eu
cd /workspace/scratch/2ad3bf610b58
R=$PWD;base="$R/restored-h3-1227";work="$R/u4-1227";U="$R/u3-1227";d="$work/candidate5157-final-cold"
m=U4TrueCurrent5157PerfectBank89RemovedFourthPointDec27R3
export PATH="$base/toolchain/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$d/objects:$work/candidate5157-trueW-cold/objects:$work/candidate5157-true132-cold/objects:$work/candidate5157-trueG-cold/objects:$work/grouped132-free4-cold/objects:$work/true1037-current-cold/objects:$work/actual-fourth-cold/objects:$work/u4-bank89-cold/objects:$work/quad-bridge-cold/objects:$work/external-upper-cold/objects:$R/u2-restore-1227/cold-quota-on-physical-Bank89:$U/cold-any89:$U/cold-bank89:$U/cold-eleven89:$R/u2-restore-1227/cold-remote-verified-official-U1-and-U2/delta:$R/u1-1227/cold-official200:$(cat h3-recovery-1227/recovered-root-physical.path)"
cd "$d";sha256sum -c SHA256SUMS >"$work/logs/actual5157-cold-members-r2.log"
mkdir -p regenerated2;cp "sources/$m.lean" regenerated2/;cd regenerated2
exec 9>>"$base/lean.lock";flock -x 9
while ! awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo;do flock -u 9;sleep 2;flock -x 9;done
{ time timeout 120 lean -j1 -M6000 -DwarningAsError=true -o "$m.olean" "$m.lean";} >"$work/logs/actual5157-cold-basenameR2.strict.log" 2>&1
if cmp "$m.olean" "../objects/$m.olean"; then
 echo "same bytes" >"$work/logs/actual5157-cold-basenameR2.compare.log"
 export LEAN_PATH="$PWD:$LEAN_PATH"
else
 echo "source regenerated raw differs; audit original exact fetched object" >"$work/logs/actual5157-cold-basenameR2.compare.log"
fi
{ time timeout 120 lean -j1 -M6000 -DwarningAsError=true ../audit/Audit.lean; } >"$work/logs/actual5157-cold-basenameR2.audit.log" 2>&1
{ time timeout 150 leanchecker -v "$m"; } >"$work/logs/actual5157-cold-basenameR2.K.log" 2>&1
sha256sum "$m.olean" "../objects/$m.olean" >>"$work/logs/actual5157-cold-basenameR2.K.log"
