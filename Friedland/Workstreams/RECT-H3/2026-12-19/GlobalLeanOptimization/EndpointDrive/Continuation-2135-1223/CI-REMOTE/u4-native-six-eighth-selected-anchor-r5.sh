#!/usr/bin/env bash
set -euo pipefail
umask 077
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}"
[[ "$CAPSULE_COMMIT" =~ ^[0-9a-f]{40}$ && "$CAPSULE_SHA" =~ ^[0-9a-f]{64}$ ]]
test "$(sha256sum "$(readlink -f "$0")" | cut -d' ' -f1)" = "$CAPSULE_SHA"
root='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223'
test "$CAPSULE_PATH" = "$root/CI-REMOTE/u4-native-six-eighth-selected-anchor-r5.sh"
work=$(mktemp -d "$RUNNER_TEMP/h3-u4-native-six-eighth.XXXXXXXX")
cd "$work"
mkdir input base-input rt data-parts
df -k "$work"; grep -E '^Mem(Total|Available):' /proc/meminfo
# Actual standard runner was measured over 84GB. Do not start if runner
# lacks room to hold exact 5GiB native + pinned standard + runtime/cache.
test "$(df -Pk "$work" | awk 'END {print $4}')" -ge 14680064
get() { curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --connect-timeout 30 --max-time "${3:-120}" "$1" -o "$2"; }
raw=https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research
while read -r part bytes sha;do
    get "$raw/$CAPSULE_COMMIT/$root/CI-REMOTE/$part" "data-parts/$part"
    test "$(wc -c < "data-parts/$part")" = "$bytes"
    printf '%s  data-parts/%s\n' "$sha" "$part" | sha256sum -c -
done <<'PARTS'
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
PARTS
cat data-parts/u4-native-six-eighth-external-data.tar.xz.part* > native-data.tar.xz
printf '%s  native-data.tar.xz\n' 'b5ed166011aa6f91b8ed4f6b5a99f70790661a971f7aa0240afa80d92630c6e9' | sha256sum -c -
tar -xJf native-data.tar.xz -C input
(cd input;sha256sum -c INPUT-SHA256SUMS)
# Only confirmed missing native frontend supplemental facets of one helper:
# four immutable original P61 members, no generated/fabricated side object.
mkdir transport-r3
get "$raw/$CAPSULE_COMMIT/$root/CI-REMOTE/u4-native-six-eighth-four-exact-original-facets-r3.tar.xz" native-facets-r3.tar.xz
printf '%s  native-facets-r3.tar.xz\n' 'aae745f1219b508be85f40b34a1307400b337cd93f56f1937a61542338ce75ad' | sha256sum -c -
tar -xJf native-facets-r3.tar.xz -C transport-r3
(cd transport-r3;sha256sum -c SHA256SUMS)
# Distinct smaller genuine Eighth anchor + lazy original declaration replay.
# No identical full native frontend OOM run and no old proof recompilation.
mkdir anchor-r4 anchor-r4-parts
while read -r part bytes sha;do
    get "$raw/$CAPSULE_COMMIT/$root/CI-REMOTE/$part" "anchor-r4-parts/$part"
    test "$(wc -c < "anchor-r4-parts/$part")" = "$bytes"
    printf '%s  anchor-r4-parts/%s\n' "$sha" "$part" | sha256sum -c -
done <<'R4PARTS'
u4-native-six-eighth-selected-anchor-r4-data.tar.xz.part000 100000 06a9f617028672d009ff94c3891a09a30756fa5bbc353bb94d7cc0c7589a4bd3
u4-native-six-eighth-selected-anchor-r4-data.tar.xz.part001 100000 4a00525530463cdc81d635e84c734a5710c27b33e237f6fa292c1f3d2fc4a63b
u4-native-six-eighth-selected-anchor-r4-data.tar.xz.part002 100000 d3f3e84b23cd717331f3365b80ac778510bcd6c21956bff02550f0010b9a64c9
u4-native-six-eighth-selected-anchor-r4-data.tar.xz.part003 53908 c9c8ed45c5646315ed337a829c3d837cb0efd2c1d934c1f04df6fb4509785c54
R4PARTS
cat anchor-r4-parts/u4-native-six-eighth-selected-anchor-r4-data.tar.xz.part* > anchor-r4-data.tar.xz
printf '%s  anchor-r4-data.tar.xz\n' 'f93a4b20674d94097ea5fbac85c7ac6ec00ff1b7e90f96fc5c80274db539551a' | sha256sum -c -
tar -xJf anchor-r4-data.tar.xz -C anchor-r4
(cd anchor-r4;sha256sum -c SHA256SUMS)
# Actual prior standalone Eighth scope already compiled ordinary strict in
# R4 (2.004 sec, standard three). Preserve original raw; fix only omitted
# YearEnd in audit. No recompile of the accepted ordinary phase.
mkdir r5-audit-fix prior-scope-r4
get "$raw/$CAPSULE_COMMIT/$root/CI-REMOTE/u4-native-six-eighth-selected-anchor-r5-actual-scope-raw-audit-only.tar.xz" r5-audit-only.tar.xz
printf '%s  r5-audit-only.tar.xz\n' 'b823733f8b1e266a779f982676d6249f7c5e957e32a413c3e4852c649f499374' | sha256sum -c -
tar -xJf r5-audit-only.tar.xz -C r5-audit-fix
(cd r5-audit-fix;sha256sum -c SHA256SUMS)
cp r5-audit-fix/AuditU4OriginalTrueEighthScopeEquivalenceOnlyOnItsUnchangedIndependentFourthPortDec28.lean anchor-r4/
cp r5-audit-fix/verify-selected-native-eighth-and-old-root-on-smaller-anchor.py anchor-r4/
scope_prior=H3-CI-R4-eighth-scope-only-Ordinary-Raw-Only-Pending-Type-Or-K-Dec28.tar.xz
get "$raw/a6340ee7eae2feda3335873cb3e0514a3de0296e/$root/CI-REMOTE/Returns/161615903562-$scope_prior.b64.txt" prior-scope.b64
base64 -d prior-scope.b64 > "$scope_prior"
printf '%s  %s\n' '0b0f9b2cced1f0c93799229a02b58f54937ac69434eae3f8e458fbf06f5f1bf2' "$scope_prior" | sha256sum -c -
tar -xJf "$scope_prior" -C prior-scope-r4
(cd prior-scope-r4;sha256sum -c SHA256SUMS)
export H3_PRIOR_EIGHTH_SCOPE_ORDINARY_RAW_SHA=a155e1145b74c3fb086bc86aa998fe38f071b813d14f259d5de43c740c4b0bcc
printf '%s  %s\n' "$H3_PRIOR_EIGHTH_SCOPE_ORDINARY_RAW_SHA" prior-scope-r4/U4OriginalTrueEighthScopeEquivalenceOnlyOnItsUnchangedIndependentFourthPortDec28.olean | sha256sum -c -



# Restore only the prior exact standard pin table, not any previous proof run.
get "$raw/f0b3213c2e64d7192119f25475a0911adc86446d/$root/CI-REMOTE/u4-sharp-exact-capsule-data.tar.xz" fixed-base.tar.xz
printf '%s  fixed-base.tar.xz\n' '74a110762039a5e8835a6e8166e571cf9a9ebd4312777eb52825ac6e1f8151f1' | sha256sum -c -
tar -xJf fixed-base.tar.xz -C base-input ./standard-pins.tsv.gz
printf '%s  base-input/standard-pins.tsv.gz\n' '7a0513aab66fd233cc5a57ec0d7d633f76bb08a9328da842eb67066682a3b34c' | sha256sum -c -
# Original official Lean4.33.1 and Mathlib pin. No secrets and no private cache.
asset=lean-4.33.1-linux.tar.zst
get "https://github.com/leanprover/lean4/releases/download/v4.33.1/$asset" "$asset" 900
printf '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235  %s\n' "$asset" | sha256sum -c -
tar --zstd -xf "$asset" -C rt
export LEAN_FIXED_BIN="$work/rt/lean-4.33.1-linux/bin"
export PATH="$LEAN_FIXED_BIN:$PATH"
test -x "$LEAN_FIXED_BIN/leanchecker"
lean --version | grep -Fx 'Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'
unset LEAN_PATH LEAN_KERNEL_PATH
# Build/check the small actual generator FIRST, before costly native restore.
python3 anchor-r4/verify-selected-native-eighth-and-old-root-on-smaller-anchor.py generator

git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
git -C mathlib fetch --no-tags --depth=1 origin 0df444a360eaa60ab8c11dca51a86af692955474
git -C mathlib checkout -q --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
(cd mathlib; printf '%s\n' '3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71  lean-toolchain' '1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03  lake-manifest.json' | sha256sum -c -)
mapfile -t front < <(python3 -c 'import gzip,json; print("\n".join(json.load(gzip.open("input/exact-native-provider-plan.json.gz"))["standard_frontier"]))')
test "${#front[@]}" = 18
(cd mathlib; lake exe cache get "${front[@]}")
export STANDARD_LP="$(cd mathlib && lake env printenv LEAN_PATH):$work/rt/lean-4.33.1-linux/lib/lean"
test -n "$STANDARD_LP"
python3 transport-r3/restore-and-verify-actual-native-six-eighth-r3.py standard
# Restore the exact current official and old accepted raw without any Lean recheck.
python3 transport-r3/restore-and-verify-actual-native-six-eighth-r3.py restore
python3 - <<'FACETS'
import pathlib,json,hashlib
D=pathlib.Path('transport-r3');O=pathlib.Path('objects')
p=json.loads((D/'native-four-facets-original-custody-and-actual-restore-diagnostic.json').read_text())
h=lambda b:hashlib.sha256(b).hexdigest()
assert p['actual_old_native_module_count']==7739 and len(p['actual_old_native_side_facets'])==4
assert h((O/'H3ConjHelperSlim2135.olean').read_bytes())==p['actual_old_native_primary_raw']
for d in p['actual_old_native_side_facets']:
    assert d['module']=='H3ConjHelperSlim2135'
    n=d['name'];b=(D/n).read_bytes()
    assert len(b)==d['bytes'] and h(b)==d['sha256']
    with (O/n).open('xb') as f:f.write(b)
    assert h((O/n).read_bytes())==d['sha256']
    print('ORIGINAL NATIVE SIDE FACET EXACT',n,len(b),d['sha256'])
FACETS

df -k "$work"; grep -E '^Mem(Total|Available):' /proc/meminfo
# First ordinary exact generic Eighth scope lemma without old full root;
# then lazy selected exact original native six proof (stock doCheck + K);
# then exact literal six Eighth root ordinary strict/type/std3/K.
python3 anchor-r4/verify-selected-native-eighth-and-old-root-on-smaller-anchor.py proof
# For a separately approved next consumer in this same runner only;
# never rerun these already verified archive recoveries or original Lean proofs.
export H3_ACTUAL_NATIVE_OBJECTS="$work/objects"
export H3_ACTUAL_EIGHTH_ROOT_RAW_SHA="$(cat eighth-actual-root.sha)"
export H3_ACTUAL_POOL_ARCHIVES="$work/archives"
export H3_ACTUAL_LATEST_SIX_ROOT_MODULE=NativeSixAfterTheExactOriginalEighthGapOnCurrentFourthAndOtherFiveIdenticalDec28
export H3_ACTUAL_LATEST_SIX_MODULE="$H3_ACTUAL_LATEST_SIX_ROOT_MODULE"
export H3_ACTUAL_LATEST_SIX_ROOT_THEOREM="RectangularH3.Backwards107.YearEnd.NativeSixAfterTheExactOriginalEighthGapOnCurrentFourthAndOtherFiveIdenticalDec28.exactCurrent"
export H3_ACTUAL_LATEST_SIX_ROOT_RAW_SHA="$H3_ACTUAL_EIGHTH_ROOT_RAW_SHA"
export H3_ACTUAL_LATEST_SIX_ROOT_RAW_PATH="$H3_ACTUAL_NATIVE_OBJECTS/$H3_ACTUAL_LATEST_SIX_ROOT_MODULE.olean"

python3 - <<'PYCODE'
import os,json,pathlib
d={k:os.environ[k] for k in ('H3_ACTUAL_NATIVE_OBJECTS','H3_ACTUAL_EIGHTH_ROOT_RAW_SHA','LEAN_FIXED_BIN','STANDARD_LP')}
p=pathlib.Path(os.environ['RUNNER_TEMP'])/'h3-u4-native-six-eighth-successful-actual-native-environment.json'
with p.open('x') as f:json.dump(d,f)
PYCODE
echo 'Actual sixth-root eighth bridge accepted by strict/type/independent K; new cut count remains conditional on independent scope witness. No old proof recomputation.'

# User priority: first exact Eighth, THEN both original finite caps on the
# same actual native six inputs. The U3 High423 local proof is preserved but
# cannot be used on a cap-weakened/stale residual; it is a later exact rebase.
hook="$work/after-verified-selected-eighth-exact-original-FA949-FB5618-r4.sh"
get "$raw/$CAPSULE_COMMIT/$root/CI-REMOTE/after-verified-selected-eighth-exact-original-FA949-FB5618-r4.sh" "$hook"
printf '%s  %s\n' 'e2fe2e6f3f6b3f70f762d472b1b3b41c851739c12d90b42d7d813eaf09c2033d' "$hook" | sha256sum -c -
bash "$hook"
