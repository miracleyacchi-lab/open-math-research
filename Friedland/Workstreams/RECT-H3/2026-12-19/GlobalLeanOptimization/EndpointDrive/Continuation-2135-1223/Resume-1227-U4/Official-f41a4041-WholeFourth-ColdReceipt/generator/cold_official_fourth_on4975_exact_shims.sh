set -eu
cd /workspace/scratch/2ad3bf610b58
R=$PWD;base="$R/restored-h3-1227";w="$R/u4-1227";F="$R/finite-high-1227/fc16";U="$R/u2-restore-1227/official-on-adopted-U5-f9d6e041-true-U2-remotecold";D="$w/official-fourth-on-adopted-4975235b";cold="$D/remote-cold-root"
m=OfficialH3AfterWholeOriginalFourthV24QuadraticDualAndTwoChartsOnlyOnAdopted4975235BDec27
parentm=ActualH3AfterTheTwoPhysicalNativeSecondBankExclusionsOnEverySecondScopeOnAdoptedF9D6E041Dec27
test "$(sha256sum "$U/$parentm.olean"|cut -d' ' -f1)" = 4975235b0abeae6954c4de38e53ad2bf2fe6a627445f6bd6e53e81b3b6046cb7
Q="$F/two-small-canonical-supplier-shims-for-all-three-finite-boxes-v34/remote-return-exact-physical"
test "$(sha256sum "$Q/Peak/PeakArithmetic.olean"|cut -d' ' -f1)" = df75785bad87ff31f817d1f9a683d3d55f8415319706c118c12284a864682021
test "$(sha256sum "$Q/Four/U5TrueOriginalLongShiftFourPhysicalTheoremsOnCurrentRootDec27.olean"|cut -d' ' -f1)" = 78c702fb14ab14e7b5b923cb65f2f7fa1388eb06036e6d451019804e57780eda
parent="$(cat "$U/verified-physical.path")"
quad="$w/fourth-exact-dual-central16-peak-cold/regenerated:$w/dual89-r2-cold/objects:$F/peak-two-real-remote-sources-physical-v14:$(cat "$F/cold-complete16-and-actual-universal-FC-dec27/physical.path")"
dynamic="$(cat "$F/cold-original-FC25116-from-the-two-existing-pinned-deltas-dec27/physical.path")"
prune="$F/staged-only-six-physical-parents-for-the-next-three-box-official-dec27/objects"
physical="$Q/Peak:$Q/Four:$parent:$quad:$dynamic:$prune"
export PATH="$base/toolchain/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$physical"
cd "$cold";sha256sum -c SHA256SUMS >"$D/logs/cold-members.log"
mkdir -p regenerated;cp "sources/$m.lean" regenerated/;cd regenerated
exec 9>>"$base/lean.lock";flock -x 9
while ! awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo;do flock -u 9;sleep 2;flock -x 9;done
{ time timeout 150 lean -j1 -M6000 -DwarningAsError=true -o "$m.olean" "$m.lean"; } >"$D/logs/official-cold.strict.log" 2>&1
cmp "$m.olean" "../objects/$m.olean"
export LEAN_PATH="$PWD:$LEAN_PATH"
{ time timeout 150 lean -j1 -M6000 -DwarningAsError=true ../audit/Audit.lean; } >"$D/logs/official-cold.audit.log" 2>&1
{ time timeout 180 leanchecker -v "$m"; } >"$D/logs/official-cold.K.log" 2>&1
sha256sum "$m.lean" "$m.olean" "../objects/$m.olean" >>"$D/logs/official-cold.K.log"
printf '%s\n' "$PWD:$physical" >"$D/official-f41a4041-physical.path"
