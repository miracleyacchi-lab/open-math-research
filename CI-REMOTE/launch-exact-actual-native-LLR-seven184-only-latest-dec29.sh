#!/usr/bin/env bash
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN
: "${RUNNER_TEMP:?}" "${GITHUB_RUN_ID:?}" "${CAPSULE_ID:?}" "${GITHUB_REPOSITORY:?}" "${GITHUB_REF_NAME:?}"
test "$GITHUB_REPOSITORY" = miracleyacchi-lab/open-math-research
test "$GITHUB_REF_NAME" = research/rect-h3-global-lean-plan-20261219
test "$CAPSULE_ID" = u2-native-llr-seven184-graft-only
root=Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE
raw=https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research
place() {
 local commit="$1" path="$2" sha="$3" d="$4"
 [[ "$commit" =~ ^[a-f0-9]{40}$ && "$sha" =~ ^[a-f0-9]{64}$ ]]
 mkdir "$d"
 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --connect-timeout 30 --max-time 120 "$raw/$commit/$path" -o "$d.tar.xz"
 printf '%s  %s\n' "$sha" "$d.tar.xz"|sha256sum -c -
 python3 - "$d.tar.xz" "$d" <<'PYPLACE'
import tarfile,sys,pathlib,hashlib
p,d=map(pathlib.Path,sys.argv[1:]);assert p.stat().st_size<2*1024*1024
H=lambda b:hashlib.sha256(b).hexdigest()
with tarfile.open(p,'r:xz')as t:
 seen=set()
 for e in t:
  n=pathlib.PurePosixPath(e.name)
  assert e.isfile() and not n.is_absolute() and '..' not in n.parts and e.name not in seen and e.size<2*1024*1024
  seen.add(e.name);f=d/e.name;f.parent.mkdir(exist_ok=True,parents=True);f.write_bytes(t.extractfile(e).read())
led={n:h for h,n in (l.split('  ',1)for l in(d/'SHA256SUMS').read_text().splitlines())}
assert set(led)|{'SHA256SUMS'}==seen and all(H((d/n).read_bytes())==h for n,h in led.items())
PYPLACE
 (cd "$d";sha256sum -c --quiet SHA256SUMS)
}
export H3_REVIEWED_DRAFT_DIR="$RUNNER_TEMP/actual-LLR-graft-old-exact-native"
place 255a2d5642ffbb5a3503f452fce20b01606a56b9 "$root/H3-Native-Current-LLL-15-Or11-Original-ArbitraryScope-Exact-One-Hydration-Remote-Source-Only-Dec29.tar.xz" b56ac4964c91a686d925c2699f91b7c911a3dce74a3f25edf690e1d98941d33c "$H3_REVIEWED_DRAFT_DIR"
export H3_R4_SOURCE_DIR="$RUNNER_TEMP/actual-LLR-graft-r4-donor-final-old"
place adae1661f87028ba6c4551285579093ff6c87c7d "$root/H3-Native-Current-LLL-R4-Alpha6-And-ImplicitAxes2-Only-New-Donor-Final-Source-Only-Dec29.tar.xz" f7e574f56d0a98b6922a0a096a722e87a09d72c033ee7f7f5835382d17cc0fd2 "$H3_R4_SOURCE_DIR"
export H3_R4_TRANSPORT_RETRY_DIR="$RUNNER_TEMP/actual-LLR-graft-r4t-old-transport"
place a1db304e319de8c8d81b40ea09aebedcc4396e7e "$root/H3-Native-Current-LLL-R4T-Bounded2-Transport-Only-Exact-Corrected-Donor-Source-Only-Dec29.tar.xz" c1f932357101c37d1bd4a94119b72b43f941327223aca7aa865494bd6176913a "$H3_R4_TRANSPORT_RETRY_DIR"
export H3_LOW_D_SOURCE_DIR="$RUNNER_TEMP/actual-LLR-old-exact-low-d"
place 0f1918bb7824f6c4f69cb15d7d899a5e5a696b48 "$root/H3-U2-Native-High-Right-Low-Defect-2-4-Width3499-Pivot184-R2-Only-Observed-Receipt-FQN-Source-Only-Dec29.tar.xz" b88c2012f311611d39a9638b0de50386b3e0209e391d22b4d03fc8cbdada5027 "$H3_LOW_D_SOURCE_DIR"
export H3_LLR_GRAFT_SOURCE_DIR="$RUNNER_TEMP/actual-native-llr-seven184-source"
place '137c6854a1c4fda59bcac1d0e9979716d3c801ad' 'CI-REMOTE/H3-U2-Actual-LLR-Only-Seven184-Width3499-Graft-With-Exact-ABC-Actual-Pins-Core-Sources-And-Independent-Publisher-Source-Only-Dec29.tar.xz' '37db3f32da96631741295ba25c85d831fff739af4560c548bb091f3f3fdcfc53' "$H3_LLR_GRAFT_SOURCE_DIR"
export H3_LLR_PARENT_CATALOG="$H3_LLR_GRAFT_SOURCE_DIR/ACTUAL-ABC-IMMUTABLE-RETURN-CATALOG.json"
# For actual later accepted parent, explicitly place its independently pinned
# restore hook inside the reviewed source bundle and set both exact fields.
if [[ -f "$H3_LLR_GRAFT_SOURCE_DIR/ACTUAL-NEWER-PARENT-RESTORE-HOOK-PIN.json" ]];then
 mapfile -t x < <(python3 - "$H3_LLR_GRAFT_SOURCE_DIR/ACTUAL-NEWER-PARENT-RESTORE-HOOK-PIN.json" <<'PY'
import pathlib,json,sys
q=json.load(open(sys.argv[1]));n=q['hook'];assert pathlib.Path(n).name==n
print(n);print(q['sha256'])
PY
 )
 test "${#x[@]}" -eq 2
 export H3_LLR_NEWER_PARENT_RESTORE_HOOK="$H3_LLR_GRAFT_SOURCE_DIR/${x[0]}" H3_LLR_NEWER_PARENT_RESTORE_HOOK_SHA="${x[1]}"
fi
python3 "$H3_LLR_GRAFT_SOURCE_DIR/publish-only-actual-native-LLR-seven184-dec29.py" --selftest
export H3_ACTUAL_OUTPUT_DIR="$RUNNER_TEMP/actual-native-llr-seven184-output-$GITHUB_RUN_ID"
bash "$H3_LLR_GRAFT_SOURCE_DIR/run-native-actual-llr-only-seven184-on-verified-latest-dec29.sh"
