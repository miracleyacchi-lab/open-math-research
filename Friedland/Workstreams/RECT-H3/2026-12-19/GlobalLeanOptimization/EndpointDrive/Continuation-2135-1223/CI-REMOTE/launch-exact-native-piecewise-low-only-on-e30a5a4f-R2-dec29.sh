#!/usr/bin/env bash
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN
: "${RUNNER_TEMP:?}" "${GITHUB_RUN_ID:?}" "${CAPSULE_ID:?}" "${GITHUB_REPOSITORY:?}" "${GITHUB_REF_NAME:?}"
test "$GITHUB_REPOSITORY" = miracleyacchi-lab/open-math-research
test "$GITHUB_REF_NAME" = research/rect-h3-global-lean-plan-20261219
test "$CAPSULE_ID" = u2-native-piecewise-low-actual-e30a5a4f-R2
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
export H3_LLR_COLD7_SOURCE_DIR="$RUNNER_TEMP/actual-LLR-cold7-verified-original-source"
place 5ec4c9f176310807fb06674d81317fa4a762be42 'CI-REMOTE/H3-Actual-Native-LLR-Final-Exact-7-Raw-Overlay-On-Actual-Cold16-R4T-Restoration-Source-Dec29.tar.xz' 0e9e3c971dd639d056857c5c989da0554ff77a58d2067efa3bfca5dafa0881eb "$H3_LLR_COLD7_SOURCE_DIR"
export H3_SQUARE_POLY_SOURCE_DIR="$RUNNER_TEMP/actual-native-square-poly-on-LLR-source"
place '26eab1b8c3706c10a434c4cd28a0a72aa12c6b38' "$root/H3-Native-LLL-Square43-Poly47-On-0bbad5ed-R2-Observed-Metadata-Key-Only-Source-Only-Dec29.tar.xz" '74a2b23df86a64955b905cdd528c9964dfaffcad7a00d0d8292c530265d9a616' "$H3_SQUARE_POLY_SOURCE_DIR"
export H3_PIECEWISE_SOURCE_DIR="$RUNNER_TEMP/actual-native-piecewise-low-on-e30-source"
place 'd92439b2598780f638827199dc9423c7d9de498b' "$root/H3-Native-LLL-e30a5a4f-PiecewiseHighLeft-ModerateLow-R2-Observed-True-Height-Only-SourceOnly-Dec29.tar.xz" caab3f1933fb353bce8078a2fe6413cf6ab7869dd21b8d1ae705ed7d1d87c761 "$H3_PIECEWISE_SOURCE_DIR"
export H3_ACTUAL_OUTPUT_DIR="$RUNNER_TEMP/actual-native-piecewise-low-on-e30-output-$GITHUB_RUN_ID"
python3 "$H3_PIECEWISE_SOURCE_DIR/verify-adopted-e30-square-poly-before-next-native-left-dec29.py"
bash "$H3_PIECEWISE_SOURCE_DIR/run-native-piecewise-then-low-over-exact-e30-square-poly-dec29.sh"
