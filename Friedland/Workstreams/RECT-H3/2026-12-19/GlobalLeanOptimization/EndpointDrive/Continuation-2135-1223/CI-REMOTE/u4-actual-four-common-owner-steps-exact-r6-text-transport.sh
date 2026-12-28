#!/usr/bin/env bash
set -euo pipefail
umask 077
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}"
[[ "$CAPSULE_COMMIT" =~ ^[0-9a-f]{40}$ && "$CAPSULE_SHA" =~ ^[0-9a-f]{64}$ ]]
test "$(sha256sum "$(readlink -f "$0")" | cut -d' ' -f1)" = "$CAPSULE_SHA"
root='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223'
test "$CAPSULE_PATH" = "$root/CI-REMOTE/u4-actual-four-common-owner-steps-exact-r6-text-transport.sh"
work=$(mktemp -d "$RUNNER_TEMP/h3-u4-four-common-owner-steps.XXXXXXXX")
cd "$work";mkdir input rt data-parts
df -k "$work";grep -E '^Mem(Total|Available):' /proc/meminfo
get() { curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --connect-timeout 30 --max-time "${3:-120}" "$1" -o "$2"; }
raw=https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research
while read -r part bytes sha;do
 get "$raw/$CAPSULE_COMMIT/$root/CI-REMOTE/$part" "data-parts/$part"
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
# Single syntax-lint update. The R1 immutable mathematical body and input stay fixed.
mkdir r2-lint-only
get "$raw/$CAPSULE_COMMIT/$root/CI-REMOTE/u4-actual-four-common-owner-steps-r2-lint-only.tar.xz" r2-lint-only.tar.xz
printf '%s  %s\n' 'a6abdb0fd90712eb2bf4fed921d59d0174818154e8d3e0a23cd2f9786f244dbc' r2-lint-only.tar.xz | sha256sum -c -
tar -xJf r2-lint-only.tar.xz -C r2-lint-only
(cd r2-lint-only;sha256sum -c SHA256SUMS)
# R3 fixes only the first observed ordinary frontend errors in units 1 & 2.
mkdir r3-actual-fixes
get "$raw/$CAPSULE_COMMIT/$root/CI-REMOTE/u4-actual-four-common-owner-steps-r3-actual-fixes.tar.xz" r3-actual-fixes.tar.xz
printf '%s  %s\n' '041ecb605280217f6da39b1c975d000b5b91284c9f9e0e4ee4caf629f8c8a322' r3-actual-fixes.tar.xz | sha256sum -c -
tar -xJf r3-actual-fixes.tar.xz -C r3-actual-fixes
(cd r3-actual-fixes;sha256sum -c SHA256SUMS)
cp "r3-actual-fixes/ActualArbitraryEvenOwnerChainPaysUniformV24SeventeenOnExactlyTheSameMarkedTableDec28.lean" "input/ActualArbitraryEvenOwnerChainPaysUniformV24SeventeenOnExactlyTheSameMarkedTableDec28.lean"
cp "r3-actual-fixes/U4AllOutsideGroupsOfAnyActualEvenRosterUseExactlyTheOneOriginalAlgebraicallyIndependentPairTableDec28.lean" "input/U4AllOutsideGroupsOfAnyActualEvenRosterUseExactlyTheOneOriginalAlgebraicallyIndependentPairTableDec28.lean"

cp "r2-lint-only/U4AnyActualEvenRosterOwnedStepFromItsTwoRealBranchesAndOneOriginalNormalizationReceiptDec28.lean" "input/U4AnyActualEvenRosterOwnedStepFromItsTwoRealBranchesAndOneOriginalNormalizationReceiptDec28.lean"

# R4: only actual 3 unused Algebra lint diagnostics and corresponding audit
# section are fixed. The prior whole noninjective branch is exact accepted raw.
mkdir r4-only-lint
get "$raw/$CAPSULE_COMMIT/$root/CI-REMOTE/u4-actual-four-common-owner-steps-r4-exact-unit1-reuse-lint-only.tar.xz.b64.txt" r4-only-lint.tar.xz.b64.txt
base64 -d r4-only-lint.tar.xz.b64.txt > r4-only-lint.tar.xz
printf '%s  %s\n' 'acd84baac7ad08135a58b3826b8615cf3d606a1beb8519d66fb39f588bf29e96' r4-only-lint.tar.xz | sha256sum -c -
tar -xJf r4-only-lint.tar.xz -C r4-only-lint
(cd r4-only-lint;sha256sum -c SHA256SUMS)
cp "r4-only-lint/U4AllOutsideGroupsOfAnyActualEvenRosterUseExactlyTheOneOriginalAlgebraicallyIndependentPairTableDec28.lean" "input/U4AllOutsideGroupsOfAnyActualEvenRosterUseExactlyTheOneOriginalAlgebraicallyIndependentPairTableDec28.lean"
cp "r4-only-lint/AuditU4AllOutsideGroupsOfAnyActualEvenRosterUseExactlyTheOneOriginalAlgebraicallyIndependentPairTableDec28.lean" "input/AuditU4AllOutsideGroupsOfAnyActualEvenRosterUseExactlyTheOneOriginalAlgebraicallyIndependentPairTableDec28.lean"
cp "r4-only-lint/verify-actual-four-common-owner-steps.py" "input/verify-actual-four-common-owner-steps.py"
# R5 actual three remaining unused Field lints: coordinate-only defs and
# theorems now have no field/Algebra section variables. Same independent
# table theorem takes its genuinely required instances explicitly.
mkdir r5-actual-lint
get "$raw/$CAPSULE_COMMIT/$root/CI-REMOTE/u4-actual-four-common-owner-steps-r5-field-lint-only.tar.xz.b64.txt" r5-actual-lint.b64.txt
base64 -d r5-actual-lint.b64.txt > r5-actual-lint.tar.xz
printf '%s  %s\n' '5abef46d6457286f8f4d65f36b86a965e8b4dad876475d27bf5cab6eca0bfb71' r5-actual-lint.tar.xz | sha256sum -c -
tar -xJf r5-actual-lint.tar.xz -C r5-actual-lint
(cd r5-actual-lint;sha256sum -c SHA256SUMS)
cp "r5-actual-lint/U4AllOutsideGroupsOfAnyActualEvenRosterUseExactlyTheOneOriginalAlgebraicallyIndependentPairTableDec28.lean" "input/U4AllOutsideGroupsOfAnyActualEvenRosterUseExactlyTheOneOriginalAlgebraicallyIndependentPairTableDec28.lean"
cp "r5-actual-lint/AuditU4AllOutsideGroupsOfAnyActualEvenRosterUseExactlyTheOneOriginalAlgebraicallyIndependentPairTableDec28.lean" "input/AuditU4AllOutsideGroupsOfAnyActualEvenRosterUseExactlyTheOneOriginalAlgebraicallyIndependentPairTableDec28.lean"
# R6 actual rank diagonal eta-argument and explicit group signature fixes;
# both previous new exact accepted objects are imported only, not recomputed.
mkdir r6-actual-injective
get "$raw/$CAPSULE_COMMIT/$root/CI-REMOTE/u4-actual-four-common-owner-steps-r6-two-accepted-reuse-actual-injective-fixes.tar.xz.b64.txt" r6-actual-injective.b64.txt
base64 -d r6-actual-injective.b64.txt > r6-actual-injective.tar.xz
printf '%s  %s\n' '3eb95fd435e7b4a338eaed6eaefe6b8e2124b03b49f2f7136ed68559fc6952f8' r6-actual-injective.tar.xz | sha256sum -c -
tar -xJf r6-actual-injective.tar.xz -C r6-actual-injective
(cd r6-actual-injective;sha256sum -c SHA256SUMS)
cp "r6-actual-injective/U4AnyActualEvenOwnerHasNoInjectiveCandidateOnOneSharedProjectiveBudgetWithoutAnIndependentRankSupplierDec28.lean" "input/U4AnyActualEvenOwnerHasNoInjectiveCandidateOnOneSharedProjectiveBudgetWithoutAnIndependentRankSupplierDec28.lean"
cp "r6-actual-injective/verify-actual-four-common-owner-steps.py" "input/verify-actual-four-common-owner-steps.py"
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
