set -eu
cd /workspace/scratch/2ad3bf610b58
R=$PWD;base="$R/restored-h3-1227";w="$R/u4-1227";F="$R/finite-high-1227/fc16";U="$R/u2-restore-1227/official-on-adopted-U5-f9d6e041-true-U2-remotecold";D="$w/official-fourth-on-adopted-4975235b"
m=OfficialH3AfterWholeOriginalFourthV24QuadraticDualAndTwoChartsOnlyOnAdopted4975235BDec27
parentm=ActualH3AfterTheTwoPhysicalNativeSecondBankExclusionsOnEverySecondScopeOnAdoptedF9D6E041Dec27
test "$(sha256sum "$U/$parentm.olean"|cut -d' ' -f1)" = 4975235b0abeae6954c4de38e53ad2bf2fe6a627445f6bd6e53e81b3b6046cb7
parent="$(cat "$U/verified-physical.path")"
shim="$F/two-small-canonical-supplier-shims-for-all-three-finite-boxes-v34"
# Wait outside the lock for the single independently verified shared
# compatibility supply from the finite lane. Never duplicate selection.
for i in $(seq 1 150); do
 test -f "$shim/compat/accepted.json" && test -f "$shim/second/accepted.json" && break
 sleep 2
done
test -f "$shim/compat/accepted.json";test -f "$shim/second/accepted.json"
python - "$shim" <<'PY2'
import pathlib,json,hashlib,sys
p=pathlib.Path(sys.argv[1])
for n in ("compat","second"):
 d=p/n;q=json.loads((d/"accepted.json").read_text())
 # The finite lane's independent K requires its accepted receipt.
 assert q.get("independent_K") is True
 print(n,q.get("module"),q.get("object_sha"))
PY2
shims="$shim/compat:$shim/second"
quad="$w/fourth-exact-dual-central16-peak-cold/regenerated:$w/dual89-r2-cold/objects:$F/peak-two-real-remote-sources-physical-v14:$(cat "$F/cold-complete16-and-actual-universal-FC-dec27/physical.path")"
dynamic="$(cat "$F/cold-original-FC25116-from-the-two-existing-pinned-deltas-dec27/physical.path")"
prune="$F/staged-only-six-physical-parents-for-the-next-three-box-official-dec27/objects"
printf '%s\n' "$shims:$parent:$quad:$dynamic:$prune" >"$D/physical-parent-direct-once.path"
export PATH="$base/toolchain/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$D/objects:$shims:$parent:$quad:$dynamic:$prune"
cd "$D/sources"
exec 9>>"$base/lean.lock";flock -x 9
while ! awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo;do flock -u 9;sleep 2;flock -x 9;done
{ time timeout 150 lean -j1 -M6000 -DwarningAsError=true -o "$D/objects/$m.olean" "$m.lean"; } >"$D/logs/$m.direct-once.strict.log" 2>&1
{ time timeout 150 lean -j1 -M6000 -DwarningAsError=true "$D/audit/Audit.lean"; } >"$D/logs/$m.direct-once.audit.log" 2>&1
{ time timeout 180 leanchecker -v "$m"; } >"$D/logs/$m.direct-once.K.log" 2>&1
sha256sum "$m.lean" "$D/objects/$m.olean" >>"$D/logs/$m.direct-once.K.log"
printf '%s\n' "$D/objects:$shims:$parent:$quad:$dynamic:$prune" >"$D/physical-full.path"
