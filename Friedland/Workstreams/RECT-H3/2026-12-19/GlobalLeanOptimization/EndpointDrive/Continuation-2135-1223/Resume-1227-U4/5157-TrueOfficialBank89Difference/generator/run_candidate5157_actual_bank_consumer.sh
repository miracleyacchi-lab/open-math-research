set -eu
cd /workspace/scratch/2ad3bf610b58
R=$PWD;base="$R/restored-h3-1227";work="$R/u4-1227";U="$R/u3-1227"
export PATH="$base/toolchain/lean-4.33.1-linux/bin:$PATH"
# Reuse same exact G/W parents and genuine any-owner bank, without importing latest
# whole official graph; no new geometry and no recomputation of accepted quota.
: "${H3_SHARED_QUOTA_COLD_PATH:?Set U2 accepted shared quota cold object dir}"
export LEAN_PATH="$work/candidate5157-trueW-cold/objects:$work/candidate5157-true132-cold/objects:$work/candidate5157-trueG-cold/objects:$work/grouped132-free4-cold/objects:$work/true1037-current-cold/objects:$work/selected:$work/actual-fourth-cold/objects:$work/u4-bank89-cold/objects:$work/quad-bridge-cold/objects:$work/external-upper-cold/objects:$H3_SHARED_QUOTA_COLD_PATH:$U/cold-any89:$U/cold-bank89:$U/cold-eleven89:$R/u2-restore-1227/cold-remote-verified-official-U1-and-U2/delta:$R/u1-1227/cold-official200:$(cat h3-recovery-1227/recovered-root-physical.path)"
cd "$work/selected"
for m in U4OriginalGrouped132At5157HardPerfectBankViaLinkedThresholdCountsDec27R2 U4Candidate51By57By848ActualCanonicalGNonhitDec27 U4Candidate51By57By848OldWExactlyTwoStillUnpaidGatesDec27R2;do test -f "$m.olean";test -s "$work/logs/$m.K.log";done
exec 9>>"$base/lean.lock";flock -x 9
while ! awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo;do flock -u 9;sleep 2;flock -x 9;done
m=U4TrueCurrent5157PerfectBank89RemovedFourthPointDec27R3
{ time timeout 120 lean -j1 -M6000 -DwarningAsError=true -o "$m.olean" "$m.lean"; } >"$work/logs/$m.strict.log" 2>&1
{ time timeout 150 leanchecker -v "$m"; } >"$work/logs/$m.K.log" 2>&1
sha256sum "$m.olean" >>"$work/logs/$m.K.log"
