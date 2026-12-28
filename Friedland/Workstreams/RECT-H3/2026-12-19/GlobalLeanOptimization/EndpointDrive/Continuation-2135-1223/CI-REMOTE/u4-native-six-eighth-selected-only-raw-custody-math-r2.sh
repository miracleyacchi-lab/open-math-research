#!/usr/bin/env bash
set -euo pipefail
umask 077
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}"
[[ "$CAPSULE_COMMIT" =~ ^[0-9a-f]{40}$ && "$CAPSULE_SHA" =~ ^[0-9a-f]{64}$ ]]
test "$(sha256sum "$(readlink -f "$0")" | cut -d' ' -f1)" = "$CAPSULE_SHA"
root='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223'
test "$CAPSULE_PATH" = "$root/CI-REMOTE/u4-native-six-eighth-selected-only-raw-custody-math-r2.sh"
work=$(mktemp -d "$RUNNER_TEMP/h3-u4-native-six-eighth.XXXXXXXX")
cd "$work"
mkdir input base-input rt data-parts
df -k "$work"; grep -E '^Mem(Total|Available):' /proc/meminfo
# Actual standard runner was measured over 84GB. Do not start if runner
# lacks room to hold exact 5GiB native + pinned standard + runtime/cache.
test "$(df -Pk "$work" | awk 'END {print $4}')" -ge 14680064
get() { curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --connect-timeout 30 --max-time "${3:-120}" "$1" -o "$2"; }
raw=https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research
# This fixed one-time custody math step must not receive publisher credentials.
test -z "${GITHUB_TOKEN:-}" && test -z "${GH_TOKEN:-}" && test -z "${H3_RESULT_TOKEN:-}"
test "$GITHUB_REPOSITORY" = miracleyacchi-lab/open-math-research
test "$GITHUB_REF_NAME" = research/rect-h3-global-lean-plan-20261219
# Do not even restore if the unique final destination is already present.
expected_dest="$raw/research/rect-h3-global-lean-plan-20261219/$root/CI-REMOTE/Returns/R6-Eighth-Selected-Custody-abdbf4fea326ac1fdda2254c19b00ede7f474cabf801435a1b512197871c8cfb/manifest.json"
status=$(curl --proto '=https' --tlsv1.2 -sL --connect-timeout 30 --max-time 60 -o /dev/null -w '%{http_code}' "$expected_dest")
test "$status" = 404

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
# R6 is DISTINCT old native root kernel-only plus seven external actual
# original module data and already accepted generic Eighth scope (no old replay).
mkdir reverse-r6 prior-scope-r5
get "$raw/$CAPSULE_COMMIT/$root/CI-REMOTE/u4-native-six-eighth-reverse-selected-r6-data.tar.xz" reverse-r6-data.tar.xz
printf '%s  reverse-r6-data.tar.xz\n' '1c2886c38842d1caddf72bc106c5972171591faa17b8c77db6cc3dc10bc02306' | sha256sum -c -
tar -xJf reverse-r6-data.tar.xz -C reverse-r6
(cd reverse-r6;sha256sum -c SHA256SUMS)
# Selected-only source. All literal eight declarations already have exact
# raw/K receipts and are not generated during this custody reproduction.
mkdir selected-custody recovery-logs prior-split-actual
get "$raw/$CAPSULE_COMMIT/$root/CI-REMOTE/u4-native-six-eighth-selected-only-raw-custody-r2-data.tar.xz.b64.txt" selected-custody-data.b64.txt
base64 -d selected-custody-data.b64.txt > selected-custody-data.tar.xz
printf '%s  selected-custody-data.tar.xz\n' '722ff3df820055e2fa20ef239aa4f340880ee58406e830c49326f59e78519000' | sha256sum -c -
tar -xJf selected-custody-data.tar.xz -C selected-custody
(cd selected-custody;sha256sum -c SHA256SUMS)
split_prior=H3-R6-Recovery-Only-Actual-Eight-Literal-Root-Exact-Split-Types-K-Full-Logs-Dec28.tar.xz
get "$raw/bafd0535c182a1e57a16d7b39845aa3b943be286/$root/CI-REMOTE/Returns/161647259443-$split_prior.b64.txt" prior-split.b64.txt
base64 -d prior-split.b64.txt > "$split_prior"
printf '%s  %s\n' '16d27db6aed6cb078dc96f775febcd52bac5c3ac3b2a3ad39d05a2e118ca60aa' "$split_prior" | sha256sum -c -
tar -xJf "$split_prior" -C prior-split-actual
(cd prior-split-actual;sha256sum -c SHA256SUMS)
quiet_restore() {
 local name="$1";shift
 if ! "$@" > "recovery-logs/$name.log" 2>&1;then
   tail -c 3000 "recovery-logs/$name.log";return 1
 fi
 printf 'SELECTED_CUSTODY_RESTORE_OK %s %s %s\n' "$name" "$(wc -c < "recovery-logs/$name.log")" "$(sha256sum "recovery-logs/$name.log"|cut -d' ' -f1)"
}

scope_prior=H3-CI-R5-Actual-Original-Eighth-Generic-Fourth-Scope-Equivalence-Only-Dec28.tar.xz
get "$raw/1c0d8128916af149e691464d6e7b7bedebc6c6cb/$root/CI-REMOTE/Returns/161619254600-$scope_prior.b64.txt" prior-scope-r5.b64
base64 -d prior-scope-r5.b64 > "$scope_prior"
printf '%s  %s\n' '4fd8269e4ee84e2b974f28b000632f38a827984ba44227e72efd2b61a04befbe' "$scope_prior" | sha256sum -c -
tar -xJf "$scope_prior" -C prior-scope-r5
(cd prior-scope-r5;sha256sum -c SHA256SUMS)
printf '%s  %s\n' 'a155e1145b74c3fb086bc86aa998fe38f071b813d14f259d5de43c740c4b0bcc' prior-scope-r5/U4OriginalTrueEighthScopeEquivalenceOnlyOnItsUnchangedIndependentFourthPortDec28.olean | sha256sum -c -
cmp prior-scope-r5/receipt.json reverse-r6/prior-scope-r5-acceptance-receipt.json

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
python3 selected-custody/verify-selected-only-exact-expected-raw-custody-dec28.py generator

git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
git -C mathlib fetch --no-tags --depth=1 origin 0df444a360eaa60ab8c11dca51a86af692955474
git -C mathlib checkout -q --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
(cd mathlib; printf '%s\n' '3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71  lean-toolchain' '1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03  lake-manifest.json' | sha256sum -c -)
mapfile -t front < <(python3 -c 'import gzip,json; print("\n".join(json.load(gzip.open("input/exact-native-provider-plan.json.gz"))["standard_frontier"]))')
test "${#front[@]}" = 18
(cd mathlib; lake exe cache get "${front[@]}" > "$work/recovery-logs/mathlib-cache.log" 2>&1) || { tail -c 3000 "$work/recovery-logs/mathlib-cache.log";exit 1; }
export STANDARD_LP="$(cd mathlib && lake env printenv LEAN_PATH):$work/rt/lean-4.33.1-linux/lib/lean"
test -n "$STANDARD_LP"
quiet_restore exact-standard-facet-restore python3 transport-r3/restore-and-verify-actual-native-six-eighth-r3.py standard
# Restore the exact current official and old accepted raw without any Lean recheck.
quiet_restore exact-original-native-archive-restore python3 transport-r3/restore-and-verify-actual-native-six-eighth-r3.py restore
python3 - > recovery-logs/original-four-native-facets.log <<'FACETS'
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
# New reverse kernel exact proof only: old root remains an existing checked import, generic Eighth scope raw is already accepted. Exact new body/type/axioms and independent K.
python3 selected-custody/verify-selected-only-exact-expected-raw-custody-dec28.py proof
