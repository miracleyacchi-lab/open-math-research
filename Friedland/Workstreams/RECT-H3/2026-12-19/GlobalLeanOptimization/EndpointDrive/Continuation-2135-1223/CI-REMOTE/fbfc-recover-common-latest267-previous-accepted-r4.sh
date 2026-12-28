#!/usr/bin/env bash
# Recovery-only deterministic exact raw reconstruction after prior accepted R3 publisher assertion.
# No prior independent K, type audit, or old proof source recompiled; original source and SHA identity mandatory.
set -euo pipefail
umask 077
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}"
test "$CAPSULE_ID" = fbfc-common-latest267-custody-recovery-r4
[[ "$CAPSULE_COMMIT" =~ ^[0-9a-f]{40}$ && "$CAPSULE_SHA" =~ ^[0-9a-f]{64}$ ]]
test "$(sha256sum "$(readlink -f "$0")" | awk '{print $1}')" = "$CAPSULE_SHA"
root='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223'
test "$CAPSULE_PATH" = "$root/CI-REMOTE/fbfc-recover-common-latest267-previous-accepted-r4.sh"
test "${GITHUB_ACTIONS:-}" = true
test "${GITHUB_REPOSITORY:-}" = miracleyacchi-lab/open-math-research
test "${GITHUB_REF_NAME:-}" = research/rect-h3-global-lean-plan-20261219
# Absolutely no publisher credentials in the mathematical stage.
test -z "${GITHUB_TOKEN:-}" && test -z "${GH_TOKEN:-}" && test -z "${H3_RESULT_TOKEN:-}"
work=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-original-latest267-common-three-grids.XXXXXXXX")
cd "$work"
mkdir input base-input rt data-parts logs
df -k "$work";grep -E '^Mem(Total|Available):' /proc/meminfo
test "$(df -Pk "$work" | awk 'END {print $4}')" -ge 14680064
awk '/^MemTotal:/{ok=($2>=14700000)} END{exit !ok}' /proc/meminfo
get(){ curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --connect-timeout 30 --max-time "${3:-120}" "$1" -o "$2"; }
raw=https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research
# One-time reviewed publisher path must not already contain an accepted manifest.
dest="$raw/research/rect-h3-global-lean-plan-20261219/$root/CI-REMOTE/Returns/FBFC-Actual-Common-Latest267-Three-Original-Physical-Grids-Dec28R2/manifest.json"
if [[ -n "${H3_ACTUAL_COMMON_GRID_PUBLISH_STAGE_DIR:-}" ]];then
 status=$(curl --proto '=https' --tlsv1.2 -sL --connect-timeout 30 --max-time 60 -o /dev/null -w '%{http_code}' "$dest")
 test "$status" = 404
fi
while read -r part n bh bn bsha;do
 get "$raw/$CAPSULE_COMMIT/$root/CI-REMOTE/$part.b64.txt" "data-parts/$part.b64.txt"
 test "$(wc -c < "data-parts/$part.b64.txt")" = "$bn"
 printf '%s  %s\n' "$bsha" "data-parts/$part.b64.txt"|sha256sum -c -
 base64 -d "data-parts/$part.b64.txt" > "data-parts/$part"
 test "$(wc -c < "data-parts/$part")" = "$n"
 printf '%s  %s\n' "$bh" "data-parts/$part"|sha256sum -c -
done <<'INPUT_PARTS'
fbfc-common-latest267-three-original-physical-grid-input-dec28R2.tar.xz.part000 220000 54079bbeea3e2d4ca9b2597edec37a23fc3968f1137c49c52773e32994446ae4 293337 2b8b40a228eda7b53839fa6d9dae1855325281f04628e442ac26a5625563139a
fbfc-common-latest267-three-original-physical-grid-input-dec28R2.tar.xz.part001 176808 f6a6c647a4b09071c56082f52fcf365ef1891c688bda3ec2126da9cd573bc79f 235745 7df7a1968827190c062effaa1e8a545a0d2b96e78f7848916ce54dc8ff479b1a
INPUT_PARTS
cat data-parts/fbfc-common-latest267-three-original-physical-grid-input-dec28R2.tar.xz.part000 data-parts/fbfc-common-latest267-three-original-physical-grid-input-dec28R2.tar.xz.part001 > input.tar.xz
test "$(wc -c < input.tar.xz)" = 396808
printf '%s  input.tar.xz\n' '9fc0d758f70f08c7a5e35843ee7a5ccc49a69e755a94c04bb6bdf6ea239725b1'|sha256sum -c -
python3 - <<'PY'
from pathlib import Path
import tarfile,hashlib,gzip,json
H=lambda b:hashlib.sha256(b).hexdigest()
with tarfile.open('input.tar.xz','r:xz') as t:
 m={x.name:t.extractfile(x).read() for x in t.getmembers() if x.isfile() and Path(x.name).name==x.name}
 assert len(m)==len(t.getmembers())==20
 sums={n:s for s,n in (x.split('  ',1) for x in m['INPUT-SHA256SUMS'].decode().splitlines())}
 assert set(sums)==set(m)-{'INPUT-SHA256SUMS'}
 assert all(H(m[n])==s for n,s in sums.items())
 for n,b in m.items(): (Path('input')/n).write_bytes(b)
p=json.loads(gzip.decompress(m['exact-native-provider-plan.json.gz']))
assert p['module_count']==11026 and p['native_count']==6153 and p['standard_facets']==29238
assert p['native_bytes']==2846429176 and len(p['archive_groups'])==4 and len(p['standard_frontier'])==18
assert sum(len(g['objects']) for g in p['archive_groups'])==6153
assert set(g['archive'] for g in p['archive_groups'])=={'H3_ProofPool63_1.tar.zst','H3_ProofPool63_2.tar.zst','H3_Common64_1.tar.zst','H3_Common64_2.tar.zst'}
assert all(g['commit']=='a38138f31a2ed39821d378e8a4f8690391c6044b' for g in p['archive_groups'])
assert p['actual_root_sha256']['Latest267']=='a126045207392f1021370e6cb29cd80fc088daf18c18db7643b335651e0fa76e'
d=json.loads(m['exact-prior-accepted-grid-donor-pins.json'])
assert len(d)==15 and sum(len(v['raw']) for v in d)==19
print('ACTUAL_COMMON_ANCHOR_INPUT_ALL_HASHES_EXACT 20; 4 original public archives; 15 exact previous proof returns /19 raw')
PY
# Exact parser-only generator correction; original data package and other sources unchanged.
printf '%s  %s\n' 'a68e9363b17ba24f54238077d8f147f030f42acadf7023af2dae8d1e77224df1' 'input/ActualCommonAnchorGridSingleImportDec28.lean'|sha256sum -c -
get "$raw/$CAPSULE_COMMIT/$root/CI-REMOTE/ActualCommonAnchorGridSingleImportDec28R3.lean" "input/ActualCommonAnchorGridSingleImportDec28.lean"
printf '%s  %s\n' '303ef595fa47cbfb7a0a9887c952fac2f4be72af0da7db18afc1eb9d38434e57' 'input/ActualCommonAnchorGridSingleImportDec28.lean'|sha256sum -c -
get "$raw/$CAPSULE_COMMIT/$root/CI-REMOTE/verify-actual-prior-native-grid-acceptance-recovery-dec28.py" "input/verify-actual-prior-native-grid-acceptance-recovery-dec28.py"
printf '%s  %s\n' 'b131d7d33e459ec456ec803998cb410b66134b6a941ed4cea254481a1b11bcda' 'input/verify-actual-prior-native-grid-acceptance-recovery-dec28.py'|sha256sum -c -
get "$raw/$CAPSULE_COMMIT/$root/CI-REMOTE/actual-prior-run52302167375-job161751481377-exact-provider-log.txt" "input/actual-prior-run52302167375-job161751481377-exact-provider-log.txt"
printf '%s  %s\n' '8178250dc2c2af93353553164b3c17ff319572adc3a04ea8bd1fe289d6fc2a40' 'input/actual-prior-run52302167375-job161751481377-exact-provider-log.txt'|sha256sum -c -
get "$raw/$CAPSULE_COMMIT/$root/CI-REMOTE/recover-previously-accepted-actual-common-grid-raw-only-dec28.py" "input/recover-previously-accepted-actual-common-grid-raw-only-dec28.py"
printf '%s  %s\n' 'bfde6e9e6fafdda7ff578170b47085d7c23abaa163eb22b46328d1841dd293a8' 'input/recover-previously-accepted-actual-common-grid-raw-only-dec28.py'|sha256sum -c -
# The exact prior independent K/type/standard3 proof evidence is mandatory before any runtime or old-native restore.
python3 input/verify-actual-prior-native-grid-acceptance-recovery-dec28.py input/actual-prior-run52302167375-job161751481377-exact-provider-log.txt
# Actual official pinned runtime, preflight strict generators BEFORE any bulk archive/native proof import.
asset=lean-4.33.1-linux.tar.zst
get "https://github.com/leanprover/lean4/releases/download/v4.33.1/$asset" "$asset" 900
printf '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235  %s\n' "$asset"|sha256sum -c -|tee logs/fixed-runtime-mathlib-pins.log
actual_runtime_sha="$(sha256sum "$asset" | awk '{print $1}')"
test "$actual_runtime_sha" = 890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
printf 'actual_runtime_sha256=%s\n' "$actual_runtime_sha"|tee -a logs/fixed-runtime-mathlib-pins.log
tar --zstd -xf "$asset" -C rt
export LEAN_FIXED_BIN="$work/rt/lean-4.33.1-linux/bin"
export PATH="$LEAN_FIXED_BIN:$PATH"
test -x "$LEAN_FIXED_BIN/leanchecker"
lean --version|grep -Fx 'Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'|tee -a logs/fixed-runtime-mathlib-pins.log
unset LEAN_PATH LEAN_KERNEL_PATH
# No already accepted strict generator/type audit replay. The exact R3 generator is elaborated once by recovery --run.
true
# Both already verified exact Mathlib six-facet tables, no other old source or proof.
get "$raw/f0b3213c2e64d7192119f25475a0911adc86446d/$root/CI-REMOTE/u4-sharp-exact-capsule-data.tar.xz" fixed-base.tar.xz
printf '%s  fixed-base.tar.xz\n' '74a110762039a5e8835a6e8166e571cf9a9ebd4312777eb52825ac6e1f8151f1'|sha256sum -c -
tar -xJf fixed-base.tar.xz -C base-input ./standard-pins.tsv.gz
printf '%s  base-input/standard-pins.tsv.gz\n' '7a0513aab66fd233cc5a57ec0d7d633f76bb08a9328da842eb67066682a3b34c'|sha256sum -c -
while read -r part bytes sha;do
 get "$raw/224f9398b0feba52bce5ad7bc9f15879aad1bed0/$root/CI-REMOTE/$part" "data-parts/$part"
 test "$(wc -c < "data-parts/$part")" = "$bytes"
 printf '%s  %s\n' "$sha" "data-parts/$part"|sha256sum -c -
done <<'STANDARD_PARTS'
u4-native-six-eighth-external-data.tar.xz.part000 100000 46962ce20b6630d0059415eeb9053d93cf36f30f49794989b0b2bf7cfd311138
u4-native-six-eighth-external-data.tar.xz.part001 100000 9610e26ec31697d1873fa1311f4e028b076a39f077c356fe6ca59fa3ec80167e
u4-native-six-eighth-external-data.tar.xz.part002 100000 f87eb69e8866ada198b33f18c6c94e879013e96eb27f0adfc2e50bcfd7d04f16
u4-native-six-eighth-external-data.tar.xz.part003 100000 fae1aeb79687a9d1fce7ce3dcfff18d9a8bca49be8fb5d835b9ab8a31f764c26
u4-native-six-eighth-external-data.tar.xz.part004 100000 7daf5c8780f3a49107448a88bf42abb1347c3019a551df91e0812bb9a659d5ce
u4-native-six-eighth-external-data.tar.xz.part005 100000 0800d828ee6f9563f059e1b1e278f8ce4b42c0582ff3595b3ef7cd1d256ab9dd
u4-native-six-eighth-external-data.tar.xz.part006 100000 d28179ff336ada61f1720eb9d42077b4708409dad287f2bd2db6783dbd22b881
u4-native-six-eighth-external-data.tar.xz.part007 100000 58e49dd6d6650ff6e4f376cc0d352a57ec0723895547c450967f85ef3762ab6f
u4-native-six-eighth-external-data.tar.xz.part008 100000 30bad8dac0139e11273f1ee8733629e1f07cea5011931f2d3b044e4f8b71aa3b
u4-native-six-eighth-external-data.tar.xz.part009 30812 2c3fc68243a83d836d1c79a8d1703db8dd6d4bf7a7b853ed050daa23ab9cd0b9
STANDARD_PARTS
cat data-parts/u4-native-six-eighth-external-data.tar.xz.part* > standard-delta-source.tar.xz
printf '%s  standard-delta-source.tar.xz\n' 'b5ed166011aa6f91b8ed4f6b5a99f70790661a971f7aa0240afa80d92630c6e9'|sha256sum -c -
tar -xJf standard-delta-source.tar.xz -C input new-8688-standard-facet-delta.tsv.gz
printf '%s  input/new-8688-standard-facet-delta.tsv.gz\n' '4ab19a4fcedbbeed9bf53a7e9b940b7a486efb72027dbf31100722d3da9c7b07'|sha256sum -c -
git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
git -C mathlib fetch --no-tags --depth=1 origin 0df444a360eaa60ab8c11dca51a86af692955474
git -C mathlib checkout -q --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
git -C mathlib rev-parse HEAD|tee -a logs/fixed-runtime-mathlib-pins.log
(cd mathlib;printf '%s\n' '3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71  lean-toolchain' '1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03  lake-manifest.json'|sha256sum -c -)|tee -a logs/fixed-runtime-mathlib-pins.log
mapfile -t front < <(python3 -c 'import gzip,json;print("\n".join(json.load(gzip.open("input/exact-native-provider-plan.json.gz"))["standard_frontier"]))')
test "${#front[@]}" = 18
(cd mathlib;lake exe cache get "${front[@]}" > "$work/logs/mathlib-cache.log" 2>&1)||{ tail -c 3000 "$work/logs/mathlib-cache.log";exit 1; }
sha256sum logs/mathlib-cache.log > logs/actual-mathlib-cache.sha256
export STANDARD_LP="$(cd mathlib && lake env printenv LEAN_PATH):$work/rt/lean-4.33.1-linux/lib/lean"
test -n "$STANDARD_LP"
python3 input/restore-common-anchor-latest267-only.py standard > logs/actual-standard-facet-restore.log 2>&1||{ tail -60 logs/actual-standard-facet-restore.log;exit 1; }
tail -5 logs/actual-standard-facet-restore.log
# Exactly 6153 ORIGINAL native raw files in four public immutable archive groups.
python3 input/restore-common-anchor-latest267-only.py restore > logs/actual-native-restore.log 2>&1||{ tail -60 logs/actual-native-restore.log;exit 1; }
tail -5 logs/actual-native-restore.log
python3 - > logs/actual-original-four-native-facets.log <<'PY'
from pathlib import Path
import json,hashlib
I=Path('input');O=Path('objects')
p=json.loads((I/'original-native-exact-four-facets-pins.json').read_text())
H=lambda b:hashlib.sha256(b).hexdigest()
assert len(p['actual_old_native_side_facets'])==4
assert H((O/'H3ConjHelperSlim2135.olean').read_bytes())==p['actual_old_native_primary_raw']
for r in p['actual_old_native_side_facets']:
 n=r['name'];b=(I/n).read_bytes();assert r['module']=='H3ConjHelperSlim2135' and len(b)==r['bytes'] and H(b)==r['sha256']
 with (O/n).open('xb') as f:f.write(b)
 assert H((O/n).read_bytes())==r['sha256']
 print('ACTUAL_NATIVE_ORIGINAL_FACET_EXACT',n,len(b),r['sha256'])
PY
cat logs/actual-original-four-native-facets.log
df -k "$work";grep -E '^Mem(Total|Available):' /proc/meminfo
python3 input/recover-previously-accepted-actual-common-grid-raw-only-dec28.py proof
