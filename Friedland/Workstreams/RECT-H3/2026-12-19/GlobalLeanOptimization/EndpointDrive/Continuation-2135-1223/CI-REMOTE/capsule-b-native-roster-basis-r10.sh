#!/usr/bin/env bash
# Exact sparse public GitHub Actions capsule B. No runner Git writes, no workflow,
# cache or artifact uploads. Reads fixed releases; prints bounded accepted-only bundle.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${GITHUB_RUN_ID:?}" "${GITHUB_SHA:?}"
W=$(mktemp -d "$RUNNER_TEMP/h3-ci-b-native-roster.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
export LC_ALL=C
PFX='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE'
R='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research'
BASE_REV=a7282ce155a0ba182c75d0ce44067c6b0c438ce3
OVER_REV=15380b1752057dd96f435263d8fa3f6ff9e1604d
OVER3_REV=dab3adbea1050ff296a5fd5c957c508907d260f2
OVER4_REV=c757fc14e792e348e35d273f99f3f43bfdd39df6
OVER5_REV=befc984ed7e9caf9475735d223557e33fdaeddde
OVER6_REV=f5f3e19ae5709523c0e67151bc1520e32380503a
OVER7_REV=1b8c9bc0a90e4d3cd6a31c7ee41eef070d9a7a8c
OVER8_REV=b456a24a3dcfa3ba31024135dff1feae9c77bf48
OVER9_REV=f54db308be35e75d73763fe9407e1dbf79cbfc88
OVER10_REV=43799938eb88628664b35e36629df44e5edf5222
OVER10=H3-CI-B-R10-OnlyObservedAndTransitivelyUnusedCharZero-LastFrameOnePending-Dec28.tar.xz
BASE=H3-CI-B-ExactNativeRosterAndPhysicalFrame12NewTargets-28OldRaw-4296StandardPins-Dec28.tar.xz
OVER=H3-CI-B-R2-ExplicitActualComplexFinAndNativeTacticImportsOverlay-Dec28.tar.xz
OVER3=H3-CI-B-R3-All13800ActualStandardProofFacetPins-OnlyVerifierOverlay-Dec28.tar.xz
OVER4=H3-CI-B-R4-ObservedThreeFrontendFixes-TwoActualAcceptedParents-RestTenOnly-Dec28.tar.xz
OVER5=H3-CI-B-R5-ThreeExactObservedFixes-FourMorePriorK-RestSixOnly-Dec28.tar.xz
OVER6=H3-CI-B-R6-TwoActualObservedFrameAndListRepairs-TwoPriorK-RemainingFourOnly-Dec28.tar.xz
OVER7=H3-CI-B-R7-ActualFinalFrameCommentAndRosterWrapperRepairs-OnePriorK-ThreePendingOnly-Dec28.tar.xz
OVER8=H3-CI-B-R8-ActualFrameProductsAndNumericRosterAuditFix-OnePriorK-LastTwoOnly-Dec28.tar.xz
OVER9=H3-CI-B-R9-OnlyActualTwoScalarCastIdentities-OnePriorRosterK-LastFrameProducts-Dec28.tar.xz
ML=0df444a360eaa60ab8c11dca51a86af692955474
LVER=4.33.1
LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
printf 'CI_B run=%s attempt=%s execution_sha=%s base_archive_rev=%s overlay_rev=%s\n' "$GITHUB_RUN_ID" "${GITHUB_RUN_ATTEMPT:-}" "$GITHUB_SHA" "$BASE_REV" "$OVER_REV"
nproc; grep -E '^Mem(Total|Available):' /proc/meminfo; df -Pk "$W"
awk '/^MemAvailable:/{seen=1;if($2<7500000)bad=1} END{exit(!seen||bad)}' /proc/meminfo
df -Pk "$W" | awk 'NR==2{exit($4<9000000)}'
cd "$W"
for p in 00 01;do
  timeout 45 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 40 "$R/$BASE_REV/$PFX/$BASE.part$p" -o "$BASE.part$p"
done
printf '%s  %s\n' 85a3846e201f14483d101e252a82e292e2f5875c26a71cb11976149205121f34 "$BASE.part00" 7ecfa18cdad5686c5f19091d69e85570c65fd19e17d5da4732c1b208cdb54a40 "$BASE.part01" | sha256sum -c -
cat "$BASE.part00" "$BASE.part01" >"$BASE"
printf '%s  %s\n' 54742b3bc65a504921cee46cb3c176f269af60dc60291e7682707dd1adca59a0 "$BASE" | sha256sum -c -
timeout 45 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 40 "$R/$OVER_REV/$PFX/$OVER" -o "$OVER"
printf '%s  %s\n' ff5b766bee1839a2f1c75d77820487e288bd5b82655a68a5f7a56928e3e0a6ea "$OVER" | sha256sum -c -
mkdir input
tar -xJf "$BASE" -C input
# Only the two unverified proof-source copies and their dependency/checksum manifest
# are overlaid in this new ephemeral verification directory. All old raw bytes fixed.
tar -xJf "$OVER" -C input
timeout 45 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 40 "$R/$OVER3_REV/$PFX/$OVER3" -o "$OVER3"
printf '%s  %s\n' 602860746f002d655cb18afa0074bb35cf5b4e8c93f195ec6d118d27d57fbb26 "$OVER3" | sha256sum -c -
tar -xJf "$OVER3" -C input
# Actual observed CI frontend fixes + the TWO exact prior-K returned parents.
timeout 45 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 40 "$R/$OVER4_REV/$PFX/$OVER4" -o "$OVER4"
printf '%s  %s\n' 53eda7da50bd883bcd50800dc78bcc4a742faf1a1ed230fcbaac0a9b8a3bc660 "$OVER4" | sha256sum -c -
tar -xJf "$OVER4" -C input
# Four further exact actual kernel accepted raw parents, not replayed.
timeout 45 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 40 "$R/$OVER5_REV/$PFX/$OVER5" -o "$OVER5"
printf '%s  %s\n' 71f9f201dd52e986baade883cc9eb056aa5360efc5738f1a332ae2f4e7069d06 "$OVER5" | sha256sum -c -
tar -xJf "$OVER5" -C input
# R5 two further original K accepted parents and only four pending targets.
timeout 45 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 40 "$R/$OVER6_REV/$PFX/$OVER6" -o "$OVER6"
printf '%s  %s\n' a1b696b780166480b8c56a5f6b6a7789ecf6677b0229a894c477695ba8f1f726 "$OVER6" | sha256sum -c -
tar -xJf "$OVER6" -C input
# Exact R6 actual outsideGroupKeys raw + two observed source fixes only.
timeout 45 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 40 "$R/$OVER7_REV/$PFX/$OVER7" -o "$OVER7"
printf '%s  %s\n' e0b5db0b0aa0feef7f32857e1d62e6efc56b69d585fa9a067ff40b8b9cfcc245 "$OVER7" | sha256sum -c -
tar -xJf "$OVER7" -C input
# The actual independent frames raw is prior K; last two only.
timeout 45 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 40 "$R/$OVER8_REV/$PFX/$OVER8" -o "$OVER8"
printf '%s  %s\n' ad3c764490278f8c907d54103e536b283b2128c39edde765c42b4d438561cad2 "$OVER8" |sha256sum -c -
tar -xJf "$OVER8" -C input
# R8 actual numeric roster K as fixed old raw; last frame products only.
timeout 45 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 40 "$R/$OVER9_REV/$PFX/$OVER9" -o "$OVER9"
printf '%s  %s\n' 8200c0eaffd64ee4e7df6c54f055530ddee84a1dfc0adc1a9974f06678f4d2d0 "$OVER9" |sha256sum -c -
tar -xJf "$OVER9" -C input
timeout 45 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 40 "$R/$OVER10_REV/$PFX/$OVER10" -o "$OVER10"
printf '%s  %s\n' 4cf31b219a95173cf974207dfbd0e0ee0ed96e983a401e693d6b3acb05f9b4a8 "$OVER10" |sha256sum -c -
tar -xJf "$OVER10" -C input
(cd input && sha256sum -c SHA256SUMS)
python3 - <<'PY'
import json
from pathlib import Path
m=json.loads(Path('input/manifest.json').read_text())
assert len(m['old_parents'])==39 and len(m['new_units'])==1
assert all(n not in m['new_units'] for n in m['R9_accepted_old_no_recompile'])
assert m['standard_recursive_source_import_pin_count']==4600
assert m['standard_compiled_proof_facets']['total_rows']==13800
assert m['standard_compiled_proof_facets']['counts']=={'.olean':4600,'.olean.private':4600,'.olean.server':4600}
assert m['fixed_Lean']=='4.33.1'
assert m['fixed_Mathlib']=='0df444a360eaa60ab8c11dca51a86af692955474'
PY
printf 'fixed_public_lean=%s fixed_mathlib=%s\n' "$LVER" "$ML"
timeout 240 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 220 "https://github.com/leanprover/lean4/releases/download/v$LVER/lean-$LVER-linux.tar.zst" -o lean.tar.zst
printf '%s  lean.tar.zst\n' "$LDIG" | sha256sum -c -
timeout 120 tar --zstd -xf lean.tar.zst
rm -- lean.tar.zst
export PATH="$W/lean-$LVER-linux/bin:$PATH"
export LEAN_NUM_THREADS=1
lean --version | tee lean.version
grep -F "version $LVER," lean.version
command -v leanchecker
git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
timeout 150 git -C mathlib fetch --depth=1 origin "$ML"
git -C mathlib checkout --quiet --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = "$ML"
(cd mathlib && printf '%s  %s\n' 1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03 lake-manifest.json 3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71 lean-toolchain | sha256sum -c -)
mapfile -t ROOTS < <(python3 - <<'PY'
import json,re
from pathlib import Path
m=json.loads(Path('input/manifest.json').read_text())
for n in sorted(m['std_direct_sha256']):
 if n.startswith('Mathlib.'):
  assert re.fullmatch(r'[A-Za-z0-9_.]+',n)
  print(n)
PY
)
test "${#ROOTS[@]}" -gt 0
printf 'public Mathlib direct cache roots=%s\n' "${#ROOTS[@]}"
# Read pinned public Mathlib cache only; no GitHub Actions cache access.
(cd mathlib && timeout 540 lake exe cache get "${ROOTS[@]}" && git diff --exit-code -- lake-manifest.json lean-toolchain)
LP=$(cd mathlib && lake env printenv LEAN_PATH)
test -n "$LP"
export H3_STD_PATH="$LP:$W/lean-$LVER-linux/lib/lean"
export H3_WORK="$W"
export PYTHONUNBUFFERED=1
df -Pk "$W"; grep -E '^Mem(Total|Available):' /proc/meminfo
python3 -u "$W/input/run-new-units.py"
