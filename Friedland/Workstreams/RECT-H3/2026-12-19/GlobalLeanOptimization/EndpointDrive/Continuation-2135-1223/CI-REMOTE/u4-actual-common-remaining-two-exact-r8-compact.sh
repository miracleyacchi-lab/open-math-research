#!/usr/bin/env bash
set -euo pipefail
umask 077
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}"
[[ "$CAPSULE_COMMIT" =~ ^[0-9a-f]{40}$ && "$CAPSULE_SHA" =~ ^[0-9a-f]{64}$ ]]
test "$(sha256sum "$(readlink -f "$0")" | cut -d' ' -f1)" = "$CAPSULE_SHA"
root='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223'
test "$CAPSULE_PATH" = "$root/CI-REMOTE/u4-actual-common-remaining-two-exact-r8-compact.sh"
work=$(mktemp -d "$RUNNER_TEMP/h3-u4-four-common-owner-steps.XXXXXXXX")
cd "$work";mkdir input rt data-parts
df -k "$work";grep -E '^Mem(Total|Available):' /proc/meminfo
get() { curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --connect-timeout 30 --max-time "${3:-120}" "$1" -o "$2"; }
raw=https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research
while read -r part bytes sha;do
 get "$raw/aa50fef1ed2dbc8e8d0703dfec2993e37a2a5b5c/$root/CI-REMOTE/$part" "data-parts/$part"
 test "$(wc -c < "data-parts/$part")" = "$bytes"
 printf '%s  data-parts/%s\n' "$sha" "$part" | sha256sum -c -
done <<'PARTS'
u4-actual-four-common-owner-steps-exact-data.tar.xz.part000 100000 5717dec5a2e135db8b1ad9553232ab3b817d2390c906f65d2709dc24b7b6024d
u4-actual-four-common-owner-steps-exact-data.tar.xz.part001 100000 c4dc9eaf2a14918492af070079d9698efbcf7042d1aee27c42c7d5c49549a9b0
u4-actual-four-common-owner-steps-exact-data.tar.xz.part002 15272 5260f6a53ef1874c540a7b6cb2099b36360e9b3754ed20d349a333b538f9faad
PARTS
cat data-parts/u4-actual-four-common-owner-steps-exact-data.tar.xz.part* > actual-data.tar.xz
printf '%s  actual-data.tar.xz\n' '7f11bd272810826551295183511299eb15f61c68cf67a5ce2f0cba621abcc4ce' | sha256sum -c -
tar -xJf actual-data.tar.xz -C input
(cd input;sha256sum -c SHA256SUMS)
# Only the two unaccepted modules are overlaid; exact approved objects 1 and 2
# are restored by the prior receipt-aware Python driver, never recompiled.
mkdir r8-actual-two-only
get "$raw/$CAPSULE_COMMIT/$root/CI-REMOTE/u4-actual-common-remaining-two-r8-exact-charzero-own-algebra-overlay.tar.xz.b64.txt" r8-actual-two-only.b64.txt
base64 -d r8-actual-two-only.b64.txt > r8-actual-two-only.tar.xz
printf '%s  %s\n' '040a76e7825c11831a2d9a6713f95213403c4eb56d6b2034c19af5f05ceee966' r8-actual-two-only.tar.xz | sha256sum -c -
tar -xJf r8-actual-two-only.tar.xz -C r8-actual-two-only
(cd r8-actual-two-only;sha256sum -c SHA256SUMS)
cp r8-actual-two-only/U4AnyActualEvenOwnerHasNoInjectiveCandidateOnOneSharedProjectiveBudgetWithoutAnIndependentRankSupplierDec28.lean input/U4AnyActualEvenOwnerHasNoInjectiveCandidateOnOneSharedProjectiveBudgetWithoutAnIndependentRankSupplierDec28.lean
cp r8-actual-two-only/U4AnyActualEvenRosterOwnedStepFromItsTwoRealBranchesAndOneOriginalNormalizationReceiptDec28.lean input/U4AnyActualEvenRosterOwnedStepFromItsTwoRealBranchesAndOneOriginalNormalizationReceiptDec28.lean
cp r8-actual-two-only/verify-actual-four-common-owner-steps.py input/verify-actual-four-common-owner-steps.py
# EXACT old 40 objects only, no old theorem generation.
python3 input/verify-actual-four-common-owner-steps.py restore
asset=lean-4.33.1-linux.tar.zst
get "https://github.com/leanprover/lean4/releases/download/v4.33.1/$asset" "$asset" 900
printf '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235  %s\n' "$asset" | sha256sum -c -
tar --zstd -xf "$asset" -C rt
export LEAN_FIXED_BIN="$work/rt/lean-4.33.1-linux/bin";export PATH="$LEAN_FIXED_BIN:$PATH"
test -x "$LEAN_FIXED_BIN/leanchecker"
lean --version | grep -Fx 'Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'
unset LEAN_PATH LEAN_KERNEL_PATH
git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
git -C mathlib fetch --no-tags --depth=1 origin 0df444a360eaa60ab8c11dca51a86af692955474
git -C mathlib checkout -q --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
(cd mathlib; printf '%s\n' '3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71  lean-toolchain' '1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03  lake-manifest.json' | sha256sum -c -)
mapfile -t front < <(python3 -c 'import json; print("\n".join(json.load(open("input/exact-40-native-priors-4-new-units-plan.json"))["standard_frontier"]))')
test "${#front[@]}" = 6
(cd mathlib; lake exe cache get "${front[@]}")
export STANDARD_LP="$(cd mathlib && lake env printenv LEAN_PATH):$work/rt/lean-4.33.1-linux/lib/lean"
python3 input/verify-actual-four-common-owner-steps.py standard
python3 input/verify-actual-four-common-owner-steps.py proof
echo 'Four new local physical owner proof units checked; no official H3 port or cut automatically advanced.'
