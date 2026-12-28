#!/usr/bin/env bash
# FA114 (14,15,32;r114) distinct original 116 literal historical gates only.
# Actual original stock134 narrow parent. No FA120 work, no GridSpan or cut.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fa114-original-116-literal-stock134-dec28'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-core-replay.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
M=The116ActualHistoricalNativeLiteralsOnlyAt14By15By32GenuineRank114OnSmallCanonicalOriginal134Dec28
LVER=4.33.1
ML=0df444a360eaa60ab8c11dca51a86af692955474
LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
cd "$W"
printf 'capsule=%s commit=%s path=%s sha=%s mathlib_pin=%s mathlib_imported=actual_stock134_raw_header_frontier lean=%s runtime_sha=%s\n' "$CAPSULE_ID" "$CAPSULE_COMMIT" "$CAPSULE_PATH" "$CAPSULE_SHA" "$ML" "$LVER" "$LDIG" | tee fixed-pins.log
nproc; grep -E '^Mem(Total|Available):' /proc/meminfo; df -k "$W"
awk '/^MemAvailable:/{seen=1; if($2<4450000)bad=1} END{exit(!seen||bad)}' /proc/meminfo
df -Pk "$W" | awk 'NR==2{exit ($4<6000000)}'
timeout 240 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 220 "https://github.com/leanprover/lean4/releases/download/v$LVER/lean-$LVER-linux.tar.zst" -o lean.tar.zst
printf '%s  lean.tar.zst\n' "$LDIG" | sha256sum -c - | tee runtime-check.log
timeout 120 tar --zstd -xf lean.tar.zst
rm -- lean.tar.zst
export PATH="$W/lean-$LVER-linux/bin:$PATH"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$W"
export LEAN_KERNEL_PATH="$W"
lean --version | tee lean.version
grep -F "version $LVER," lean.version
test "$(command -v lean)" = "$W/lean-$LVER-linux/bin/lean"
test "$(command -v leanchecker)" = "$W/lean-$LVER-linux/bin/leanchecker"
(
  cd "$W/lean-$LVER-linux/lib/lean"
  printf '%s  %s\n' 9ed3667be31b6ce04b831418a8bc9e99c44804b8ddaf52f6ebbdebfd26d8409e Init.olean c94f010d3e1d6d4e6dc45c23fd61b0ad1e6e16b9f3e122233831303fdf9e553b Init/Data/Nat/Div/Lemmas.olean | sha256sum -c -
) | tee standard-check.log
emit_verified_return() {
  local a="$1" n="$2" bytes sha p ps pn pc
  bytes=$(wc -c < "$a");sha=$(sha256sum "$a"|cut -d' ' -f1)
  if (( bytes<=1048576 ));then
    printf 'H3_ARTIFACT_BEGIN %s %s %s\n' "$n" "$bytes" "$sha"
    base64 -w 3000 "$a" | sed 's/^/H3_ARTIFACT_CHUNK /'
    printf '\nH3_ARTIFACT_END %s\n' "$sha"
  else
    # Numbered pieces (600,000 bytes or less), ordered and aggregate checked.
    split -b 600000 -d -a 3 "$a" "$a.part"
    local -a parts=("$a".part[0-9][0-9][0-9])
    pc=${#parts[@]}
    [[ "$pc" -ge 2 ]]
    [[ "$(cat "${parts[@]}" | sha256sum | cut -d' ' -f1)" == "$sha" ]]
    printf 'H3_ARTIFACT_AGGREGATE_BEGIN %s %s %s %s\n' "$n" "$bytes" "$sha" "$pc"
    for p in "${parts[@]}"; do
      ps=$(sha256sum "$p"|cut -d' ' -f1);pn=$(wc -c < "$p")
      (( pn<=600000 && pn>0 ))
      printf 'H3_ARTIFACT_BEGIN %s %s %s\n' "$(basename "$p")" "$pn" "$ps"
      base64 -w 3000 "$p" | sed 's/^/H3_ARTIFACT_CHUNK /'
      printf '\nH3_ARTIFACT_END %s\n' "$ps"
    done
    printf 'H3_ARTIFACT_AGGREGATE_END %s %s %s\n' "$n" "$sha" "$pc"
  fi
}


cat > Original116.lean <<'SOURCE_EOF'
import U1AndFiniteGenuineSharedOriginalP71Scope134SelectedFromTheAuthenticDonorsDec26
namespace RectangularH3.Backwards107.YearEnd.RealHistoricalNativeAt114Dec28
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option linter.style.longLine false
theorem cut114_1: ¬RectangularH3.Backwards107.finiteNegative387HitNext 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.finiteNegative387HitNext at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_2: ¬RectangularH3.Backwards107.thirdMatchingResidueHitNext 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.thirdMatchingResidueHitNext at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_3: ¬RectangularH3.Backwards107.thirdPencilHitNext 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.thirdPencilHitNext at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_4: ¬RectangularH3.Backwards107.thirdSpareOwnerHitNext 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.thirdSpareOwnerHitNext at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_5: ¬RectangularH3.Backwards107.sixOneActualHit 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.sixOneActualHit at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_6: ¬RectangularH3.Backwards107.thirdG9PureHitNext 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.thirdG9PureHitNext at h; omega
  | decide +kernel
theorem cut114_7: ¬RectangularH3.Backwards107.thirdArchiveBinaryHitNext 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.thirdArchiveBinaryHitNext at h; omega
  | decide +kernel
theorem cut114_8: ¬RectangularH3.Backwards107.thirdWideNonFourHitNext 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.thirdWideNonFourHitNext at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_9: ¬RectangularH3.Backwards107.thirdDirectFourHitNext 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.thirdDirectFourHitNext at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_10: ¬RectangularH3.Backwards107.thirdAllFourHitNext 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.thirdAllFourHitNext at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_11: ¬RectangularH3.Backwards107.thirdArchiveOutsideHitNext 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.thirdArchiveOutsideHitNext at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_12: ¬RectangularH3.Backwards107.archiveWingConstructiveHitNext 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.archiveWingConstructiveHitNext at h
  exact absurd h.1.2.2.2.2 (by decide +kernel)
theorem cut114_13: ¬RectangularH3.Backwards107.thirdWingG9PureHit2305 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.thirdWingG9PureHit2305 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_14: ¬RectangularH3.Backwards107.thirdWingThinA14FirstHit2329 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.thirdWingThinA14FirstHit2329 at h
  exact absurd h.2.1 (by decide +kernel)
theorem cut114_15: ¬RectangularH3.Backwards107.thirdWingThinA14SecondHit2348 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.thirdWingThinA14SecondHit2348 at h
  exact absurd h.2.1 (by decide +kernel)
theorem cut114_16: ¬RectangularH3.Backwards107.thirdWingThinA15FirstHit0004 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.thirdWingThinA15FirstHit0004 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_17: ¬RectangularH3.Backwards107.thirdWingThinA15SecondHit0004 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.thirdWingThinA15SecondHit0004 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_18: ¬RectangularH3.Backwards107.thirdWingThinA15ThirdHit0024 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.thirdWingThinA15ThirdHit0024 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_19: ¬RectangularH3.Backwards107.centeredSevenPairedHit0115 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.centeredSevenPairedHit0115 at h; omega
  | decide +kernel
theorem cut114_23: ¬RectangularH3.Backwards107.thirdWingA16FirstHit0718 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.thirdWingA16FirstHit0718 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_24: ¬RectangularH3.Backwards107.thirdWingA16SecondHit0734 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.thirdWingA16SecondHit0734 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_25: ¬RectangularH3.Backwards107.thirdWingA16ThirdHit0749 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.thirdWingA16ThirdHit0749 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_26: ¬RectangularH3.Backwards107.thirdWingA16FourthHit0808 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.thirdWingA16FourthHit0808 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_27: ¬RectangularH3.Backwards107.thirdWingA16FifthHit0828 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.thirdWingA16FifthHit0828 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_28: ¬RectangularH3.Backwards107.thirdWingA17FirstHit0910 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.thirdWingA17FirstHit0910 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_29: ¬RectangularH3.Backwards107.thirdWingA17SecondHit0925 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.thirdWingA17SecondHit0925 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_30: ¬RectangularH3.Backwards107.sharedSpineCase3aLowIntegerHit0925 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.sharedSpineCase3aLowIntegerHit0925 at h
  exact absurd h.2.2.1 (by decide +kernel)
theorem cut114_31: ¬RectangularH3.Backwards107.sharedSpineCase3aTwoIntegerHit0941 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.sharedSpineCase3aTwoIntegerHit0941 at h
  exact absurd h.2.1 (by decide +kernel)
theorem cut114_32: ¬RectangularH3.Backwards107.sharedSpineCase3aHighIntegerHit0941 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.sharedSpineCase3aHighIntegerHit0941 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_33: ¬RectangularH3.Backwards107.thirdWingA17ThirdHit0959 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.thirdWingA17ThirdHit0959 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_34: ¬RectangularH3.Backwards107.sharedSpineCase3aTwoOddResidualHit1000 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.sharedSpineCase3aTwoOddResidualHit1000 at h
  exact absurd h.2.1 (by decide +kernel)
theorem cut114_35: ¬RectangularH3.Backwards107.thirdWingA17FourthHit1015 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.thirdWingA17FourthHit1015 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_36: ¬RectangularH3.Backwards107.case3aD9FixedRankHit1031 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.case3aD9FixedRankHit1031 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_37: ¬RectangularH3.Backwards107.thirdWingA17FifthD9Hit1031 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.thirdWingA17FifthD9Hit1031 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_38: ¬RectangularH3.Backwards107.case3aD7FixedRankHit1031 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.case3aD7FixedRankHit1031 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_39: ¬RectangularH3.Backwards107.higherWideSqrtHit1828 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.higherWideSqrtHit1828 at h; omega
  | decide +kernel
theorem cut114_40: ¬RectangularH3.Backwards107.sharedSpineCase3aHighHit0848 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.sharedSpineCase3aHighHit0848 at h
  exact absurd h.2.2 (by decide +kernel)
theorem cut114_41: ¬RectangularH3.Backwards107.higherStaticBudgetHit2018 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.higherStaticBudgetHit2018 at h; omega
  | decide +kernel
theorem cut114_42: ¬RectangularH3.Backwards107.wingA17Next5Hit2018 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.wingA17Next5Hit2018 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_43: ¬RectangularH3.Backwards107.wingA17Next6Hit2018 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.wingA17Next6Hit2018 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_44: ¬RectangularH3.Backwards107.wingA17LastHit2232 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.wingA17LastHit2232 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_45: ¬RectangularH3.Backwards107.balancedQuotaHit2232 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.balancedQuotaHit2232 at h; omega
  | decide +kernel
theorem cut114_46: ¬RectangularH3.Backwards107.d8PaperHit2232 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.d8PaperHit2232 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_47: ¬RectangularH3.Backwards107.adaptiveBalancedQuotaHit2258 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.adaptiveBalancedQuotaHit2258 at h; omega
  | decide +kernel
theorem cut114_49: ¬RectangularH3.Backwards107.remainderActualHit2258 14 15 32:=by
  have e : deficit 14 15 32 = 96 := by decide +kernel
  have r : expected 14 15 32 = 114 := by decide +kernel
  have t : L 14 15 = 27 := by decide +kernel
  unfold RectangularH3.Backwards107.remainderActualHit2258
  simp only [e,r,t]
  decide +kernel
theorem cut114_50: ¬RectangularH3.Backwards107.smallSecondActualHit2320 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.smallSecondActualHit2320 at h
  exact absurd h.2.1 (by decide +kernel)
theorem cut114_53: ¬RectangularH3.Backwards107.d2Literal458Hit2342 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.d2Literal458Hit2342 at h; omega
  | decide +kernel
theorem cut114_54: ¬RectangularH3.Backwards107.d2FirstPressureHit0005 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.d2FirstPressureHit0005 at h; omega
  | decide +kernel
theorem cut114_55: ¬RectangularH3.Backwards107.d2SixElevenHit0005 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.d2SixElevenHit0005 at h; omega
  | decide +kernel
theorem cut114_56: ¬RectangularH3.Backwards107.fixedBandHit0027 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.fixedBandHit0027 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_57: ¬RectangularH3.Backwards107.fixedG29Hit0203 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.fixedG29Hit0203 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_58: ¬RectangularH3.Backwards107.fixedD242566Hit0203 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.fixedD242566Hit0203 at h; omega
  | decide +kernel
theorem cut114_59: ¬RectangularH3.Backwards107.fixedD242772Hit0203 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.fixedD242772Hit0203 at h; omega
  | decide +kernel
theorem cut114_60: ¬RectangularH3.Backwards107.thirdG9EvenWideHitP371300 14 15 32:=by
  rintro ⟨u,q,v,t,h0,h1,ht,_,_,_,ha,_,_,_,_,mass,_⟩
  have fix:t=6:=by omega
  subst t
  exact absurd mass (by decide +kernel)
theorem cut114_61: ¬RectangularH3.Backwards107.thirdG9OddWideHit1444 14 15 32:=by
  rintro ⟨u,q,v,t,h0,h1,ht,_,_,_,ha,_,_,_,_,mass,_⟩
  have fix:t=6:=by omega
  subst t
  exact absurd mass (by decide +kernel)
theorem cut114_62: ¬RectangularH3.Backwards107.thirdG9MixedHit1702 14 15 32:=by
  rintro ⟨u,q,v,t,h0,h1,ht,_,_,_,ha,_,_,_,_,_,mass,_⟩
  have fix:t=6:=by omega
  subst t
  exact absurd mass (by decide +kernel)
theorem cut114_63: ¬RectangularH3.Backwards107.centered157Hit1818 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.centered157Hit1818 at h; omega
  | decide +kernel
theorem cut114_64: ¬RectangularH3.Backwards107.centeredPureQuotaPairHit1858 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.centeredPureQuotaPairHit1858 at h; omega
  | decide +kernel
theorem cut114_65: ¬RectangularH3.Backwards107.evenPureQuotaHit1858 14 15 32:=by
  rintro ⟨n,m0,m1,q0,q1,dim,quota⟩
  have fix:n=7:=by omega
  subst n
  have room : 7*(m0+m1)=114 := quota.2
  omega
theorem cut114_67: ¬RectangularH3.Backwards107.firstAxis447Hit1858 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.firstAxis447Hit1858 at h; omega
  | decide +kernel
theorem cut114_68: ¬RectangularH3.Backwards107.firstAxis469Hit2033 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.firstAxis469Hit2033 at h; omega
  | decide +kernel
theorem cut114_69: ¬RectangularH3.Backwards107.firstAxis7ShortShiftHit2033 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.firstAxis7ShortShiftHit2033 at h; omega
  | decide +kernel
theorem cut114_70: ¬RectangularH3.Backwards107.evenShortShiftHit2033 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.evenShortShiftHit2033 at h; omega
  | decide +kernel
theorem cut114_71: ¬RectangularH3.Backwards107.evenT2ShiftHit2113 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.evenT2ShiftHit2113 at h; omega
  | decide +kernel
theorem cut114_72: ¬RectangularH3.Backwards107.firstAxis556Hit2113 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.firstAxis556Hit2113 at h; omega
  | decide +kernel
theorem cut114_73: ¬RectangularH3.Backwards107.odd7ShortShiftHit2113 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.odd7ShortShiftHit2113 at h; omega
  | decide +kernel
theorem cut114_74: ¬RectangularH3.Backwards107.firstAxis9BelowSplitHit2113 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.firstAxis9BelowSplitHit2113 at h; omega
  | decide +kernel
theorem cut114_75: ¬RectangularH3.Backwards107.firstAxis10BelowSplitHit2113 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.firstAxis10BelowSplitHit2113 at h; omega
  | decide +kernel
theorem cut114_76: ¬RectangularH3.Backwards107.belowQSymbolicHit2159 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.belowQSymbolicHit2159 at h; omega
  | decide +kernel
theorem cut114_77: ¬RectangularH3.Backwards107.odd6ShortShiftHit2159 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.odd6ShortShiftHit2159 at h; omega
  | decide +kernel
theorem cut114_78: ¬RectangularH3.Backwards107.oddShortTailHit2159 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.oddShortTailHit2159 at h; omega
  | decide +kernel
theorem cut114_79: ¬RectangularH3.Backwards107.oddFourShortShiftHit2159 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.oddFourShortShiftHit2159 at h; omega
  | decide +kernel
theorem cut114_80: ¬RectangularH3.Backwards107.fourShortShiftHit2253 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.fourShortShiftHit2253 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_81: ¬RectangularH3.Backwards107.belowTwoSymbolicHit2253 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.belowTwoSymbolicHit2253 at h; omega
  | decide +kernel
theorem cut114_82: ¬RectangularH3.Backwards107.odd5ShortShiftHit2253 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.odd5ShortShiftHit2253 at h; omega
  | decide +kernel
theorem cut114_83: ¬RectangularH3.Backwards107.belowThree15Hit2333 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.belowThree15Hit2333 at h; omega
  | decide +kernel
theorem cut114_84: ¬RectangularH3.Backwards107.oddT2Residual6713Hit2253 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.oddT2Residual6713Hit2253 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_85: ¬RectangularH3.Backwards107.oddSevenT4Hit2333 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.oddSevenT4Hit2333 at h; omega
  | decide +kernel
theorem cut114_86: ¬RectangularH3.Backwards107.firstAxis557Hit0058 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.firstAxis557Hit0058 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_87: ¬RectangularH3.Backwards107.evenSmallShortHit0058 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.evenSmallShortHit0058 at h; omega
  | decide +kernel
theorem cut114_88: ¬RectangularH3.Backwards107.evenOwnerTwoAltHit0143 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.evenOwnerTwoAltHit0143 at h; omega
  | decide +kernel
theorem cut114_89: ¬RectangularH3.Backwards107.lowerOddBoundaryHit0225 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.lowerOddBoundaryHit0225 at h; omega
  | decide +kernel
theorem cut114_90: ¬RectangularH3.Backwards107.noncyclic7914Hit0258 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.noncyclic7914Hit0258 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_94: ¬RectangularH3.Backwards107.fiveBottomOddHit0411 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.fiveBottomOddHit0411 at h; omega
  | decide +kernel
theorem cut114_95: ¬RectangularH3.Backwards107.fiveBottomEvenHit0411 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.fiveBottomEvenHit0411 at h; omega
  | decide +kernel
theorem cut114_96: ¬RectangularH3.Backwards107.fiveGapTwoOddHit0534 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.fiveGapTwoOddHit0534 at h; omega
  | decide +kernel
theorem cut114_97: ¬RectangularH3.Backwards107.thirdG9FullRankTopHit0615 14 15 32:=by
  rintro ⟨_,_,t,h1,h2,h3,_⟩
  have fix:t=6:=by omega
  subst t
  exact absurd h3 (by decide +kernel)
theorem cut114_98: ¬RectangularH3.Backwards107.fiveGapTwoEvenHit0615 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.fiveGapTwoEvenHit0615 at h; omega
  | decide +kernel
theorem cut114_99: ¬RectangularH3.Backwards107.seven7717Hit0711 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.seven7717Hit0711 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_100: ¬RectangularH3.Backwards107.five1014Hit0812 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.five1014Hit0812 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_101: ¬RectangularH3.Backwards107.five1216Hit0853 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.five1216Hit0853 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_102: ¬RectangularH3.Backwards107.five812Hit0853 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.five812Hit0853 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_103: ¬RectangularH3.Backwards107.fourFirstExcessHit0933 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.fourFirstExcessHit0933 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_104: ¬RectangularH3.Backwards107.fiveFirstExcessHit1015 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.fiveFirstExcessHit1015 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_105: ¬RectangularH3.Backwards107.fourFirstExcessShortHit1015 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.fourFirstExcessShortHit1015 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_106: ¬RectangularH3.Backwards107.generalFirstExcessHit1015 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.generalFirstExcessHit1015 at h
  exact absurd h.2.1 (by decide +kernel)
theorem cut114_107: ¬RectangularH3.Backwards107.generalFirstExcessShortHit1015 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.generalFirstExcessShortHit1015 at h
  exact absurd h.2.2.1 (by decide +kernel)
theorem cut114_108: ¬RectangularH3.Backwards107.generalFirstExcessAllHit1059 14 15 32:=by
  first
  | intro h; unfold RectangularH3.Backwards107.generalFirstExcessAllHit1059 at h; omega
  | decide +kernel
theorem cut114_109: ¬RectangularH3.Backwards107.balancedVariableHit1059 14 15 32:=by
  unfold RectangularH3.Backwards107.balancedVariableHit1059
  have rank : expected 14 15 32 = 114 := by decide +kernel
  simp only [rank]
  omega
theorem cut114_110: ¬RectangularH3.Backwards107.five510Hit1059 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.five510Hit1059 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_111: ¬RectangularH3.Backwards107.balancedExactHit1140 14 15 32:=by
  unfold RectangularH3.Backwards107.balancedExactHit1140
  have rank : expected 14 15 32 = 114 := by decide +kernel
  simp only [rank]
  omega
theorem cut114_112: ¬RectangularH3.Backwards107.fourB9C15MultirowHit1059 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.fourB9C15MultirowHit1059 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_113: ¬RectangularH3.Backwards107.fiveM18Hit1140 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.fiveM18Hit1140 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_114: ¬RectangularH3.Backwards107.sevenShortOneEvenHit2101 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.sevenShortOneEvenHit2101 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_115: ¬RectangularH3.Backwards107.sevenShortThreeEvenHit2101 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.sevenShortThreeEvenHit2101 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_117: ¬RectangularH3.Backwards107.freePeriodRemainderHit2135 14 15 32:=by
  rintro ⟨d,m,k,p,S,_,_,_,_,_,_,_,lim,_,eq,_⟩
  change 96=27+d at eq;omega
theorem cut114_118: ¬RectangularH3.Backwards107.sevenShortFourEvenHit2135 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.sevenShortFourEvenHit2135 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_119: ¬RectangularH3.Backwards107.twoSlotPeriodHit2135 14 15 32:=by
  rintro ⟨d,m,k,p,_,_,lim,eq,_⟩
  change 96=27+d at eq;omega
theorem cut114_120: ¬RectangularH3.Backwards107.eightShortFiveAllHit2135 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.eightShortFiveAllHit2135 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_121: ¬RectangularH3.Backwards107.hybridRowPeriodHit2135 14 15 32:=by
  rintro ⟨d,q,s,k,T,U,_,lim,eq,_⟩
  change 96=27+d at eq;omega
theorem cut114_123: ¬RectangularH3.Backwards107.sevenFourAllWidthsHit2135 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.sevenFourAllWidthsHit2135 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_124: ¬RectangularH3.Backwards107.sevenOneAllWidthsHit2227 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.sevenOneAllWidthsHit2227 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_126: ¬RectangularH3.Backwards107.sevenBelowSeamAllHit2227 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.sevenBelowSeamAllHit2227 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_127: ¬RectangularH3.Backwards107.fourPositiveFourthAllHit2227 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.fourPositiveFourthAllHit2227 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_128: ¬RectangularH3.Backwards107.eightEvenTwoAllHit2227 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.eightEvenTwoAllHit2227 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_130: ¬RectangularH3.Backwards107.eightFourBothWidthsHit0031 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.eightFourBothWidthsHit0031 at h
  exact absurd h.1 (by decide +kernel)
end RectangularH3.Backwards107.YearEnd.RealHistoricalNativeAt114Dec28
SOURCE_EOF
printf '%s  Original116.lean\n' b7c9f862339e761b6bd21e14c4582cc7a8b2e35ed7e3d69235d2f62411bba815|sha256sum -c -
cat > fa114-exact-stock134-pin.json <<'PIN_EOF'
{
  "repo": "miracleyacchi-lab/open-math-research",
  "commit": "a38138f31a2ed39821d378e8a4f8690391c6044b",
  "dir": "friedland/h3/recovery-20261228",
  "archive_pins": {
    "H3-Mid-0.zip": {
      "total_bytes": 361521382,
      "partsize": 8000000,
      "part_count": 46,
      "wrapper_sha256": "ae59792cacc78c55829bbbed8b9d31fe64fafe3d9ef32dc29b64fac577363a3c"
    }
  },
  "members": [
    {
      "archive": "H3-Mid-0.zip",
      "member": "6e5153731b25/H3-U4-True-Perfect-1037-Native-Historical-Remaining-Nine-Roots-134-Canonical-Originals-Dec27.tar.xz",
      "uncompressed_bytes": 4303540,
      "compressed_bytes": 4304850,
      "header_offset": 178927102,
      "CRC": 2001734155,
      "expected_sha256": "6e5153731b256eb16f0882a770f566cc232ad84852460ff6e5a12ca9f48b5dc2"
    }
  ],
  "native_parents": {
    "U1AndFiniteGenuineSharedOriginalP71Scope134SelectedFromTheAuthenticDonorsDec26.olean": {
      "sha256": "b567bd9d60c2e2696e8c8685bdf4c6bdf94b6640d9ce6d9d39cf43a93756765f",
      "bytes": 381392,
      "member": "parents/U1AndFiniteGenuineSharedOriginalP71Scope134SelectedFromTheAuthenticDonorsDec26.olean"
    },
    "TrueAll134OriginalCapsAtOnceFromOneRankEndpointDec25.olean": {
      "sha256": "1a43993b4239bda9b12f410f7dc3ebefce2acfe445618c50129eb9df1cd09e2d",
      "bytes": 38152,
      "member": "parents/TrueAll134OriginalCapsAtOnceFromOneRankEndpointDec25.olean"
    },
    "NativeP71OriginalOneCutCoreDec25.olean": {
      "sha256": "5d1a398ba9dc2aa9314c9231699e93973ef6e96bd40c4fb27926feee38d5cf5f",
      "bytes": 6896,
      "member": "parents/NativeP71OriginalOneCutCoreDec25.olean"
    },
    "NativeWidthEnvelopeOverFAandFBDec25.olean": {
      "sha256": "89dfa8fba5d154516dd3ea02c6144c14e33a99b8a2123e5317e699220aa20a3c",
      "bytes": 7416,
      "member": "parents/NativeWidthEnvelopeOverFAandFBDec25.olean"
    },
    "OriginalFiniteWindowOf81Dec25.olean": {
      "sha256": "0b9e3bd91fa4e89c9e0cd6c48589ebff76ed1ac94d9ae74d2a7347cd623de72c",
      "bytes": 13456,
      "member": "parents/OriginalFiniteWindowOf81Dec25.olean"
    },
    "FiniteFA81OriginalPointsOutsideFull75Dec25.olean": {
      "sha256": "f9095e75a7bd76366dc98b2d81a7dde1a1c0b74756eb8dc07c82fe545d7efed1",
      "bytes": 775880,
      "member": "parents/FiniteFA81OriginalPointsOutsideFull75Dec25.olean"
    },
    "OneRotationTruePairBudgetDec25.olean": {
      "sha256": "c7403a443693b6ae7233225cc5f1de81fb0b7ad2eb11f0c90e852569212c9406",
      "bytes": 314576,
      "member": "parents/OneRotationTruePairBudgetDec25.olean"
    },
    "OriginalFull75HitDef1353.olean": {
      "sha256": "ba8299dae04546134166d1abbcbf8940ea36ea9dbca0cd822d220cf1d9d1cd99",
      "bytes": 35744,
      "member": "parents/OriginalFull75HitDef1353.olean"
    },
    "EarlyBalancedOwners100.olean": {
      "sha256": "c31da60e0ed4e92021de68cc658717daaaf692ae16e73ab2b368198b374b4c24",
      "bytes": 429984,
      "member": "parents/EarlyBalancedOwners100.olean"
    },
    "Plateau.olean": {
      "sha256": "c7fc6689e772842e4ae82a28c444d6e9169eb1481b9f6adf6c19b13353e293e6",
      "bytes": 693624,
      "member": "parents/Plateau.olean"
    },
    "Target.olean": {
      "sha256": "cd8f49b7c670720a7ada739bb769c6f6ddec1083e559914d3f3ca3e7abc73a12",
      "bytes": 93520,
      "member": "parents/Target.olean"
    },
    "Coverage.olean": {
      "sha256": "1934c9ab8dcd0b4fa7c88afd2a62e5d1e4cef8ecc0598c2abd399ef13410445c",
      "bytes": 308040,
      "member": "parents/Coverage.olean"
    },
    "GridBase.olean": {
      "sha256": "7c75bd33d8ce38144d0c01e30db03a1d229ed1872ad37072c54f0af8a12a39a8",
      "bytes": 474296,
      "member": "parents/GridBase.olean"
    }
  }
}
PIN_EOF
cat > restore-stock134.py <<'RESTORE_EOF'
#!/usr/bin/env python3
"""Recover only exact named v395 nested members from fixed Git ZIP wrappers.
No local implicit large fetch: run explicitly in a suitably sized new remote staging dir.
Outer central metadata alone is not verification; full INNER expected SHA is mandatory.
The outer wrapper's historically fixed SHA is recorded but not claimed reverified."""
import sys,pathlib,urllib.request,zipfile,hashlib,struct,io,json,zlib,os
p=pathlib.Path
if sys.argv[1:] not in [ ['--actual-remote-recover'], [] ]:raise SystemExit('pass --actual-remote-recover')
if not sys.argv[1:]:raise SystemExit('metadata only unless explicitly invoked on adequate remote environment')
info=json.load((p(__file__).resolve().parent/'fa114-exact-stock134-pin.json').open())
dst=p.cwd()/'selected-stock134-archive'
dst.mkdir(exist_ok=False)
base='https://raw.githubusercontent.com/'+info['repo']+'/'+info['commit']+'/'+info['dir']+'/'
def get(arch,part,start,length,actualpartsize):
 name=arch+'.part%03d'%part
 req=urllib.request.Request(base+name+'?range='+str(start)+'-'+str(length),headers={'Range':f'bytes={start}-{start+length-1}'})
 with urllib.request.urlopen(req,timeout=50) as r:
  assert r.status==206,(name,r.status)
  cr=r.headers['Content-Range']
  assert cr==f'bytes {start}-{start+length-1}/{actualpartsize}',(name,cr)
  b=r.read(length+1)
  assert len(b)==length,(name,len(b),length)
  return b
def stream(arch,start,length):
 w=info['archive_pins'][arch];q=w['partsize'];total=w['total_bytes'];assert 0<=start and start+length<=total
 while length:
  part,off=divmod(start,q);size=min(q,total-part*q);k=min(length,size-off,2*1024*1024)
  yield get(arch,part,off,k,size)
  start+=k;length-=k
def read(arch,start,n):return b''.join(stream(arch,start,n))
def metadata(arch):
 w=info['archive_pins'][arch];n=w['total_bytes'];tail=read(arch,n-min(65558,n),min(65558,n))
 e=tail.rfind(b'PK\x05\x06');assert e>=0
 x=struct.unpack_from('<4s4H2IH',tail,e);size,off=x[5:7];assert 0<size<4*1024*1024
 cen=read(arch,off,size);end=bytearray(tail[e:]);struct.pack_into('<L',end,16,0)
 return zipfile.ZipFile(io.BytesIO(cen+bytes(end)))
def materialize(item,zip0):
 arch=item['archive'];z=zip0.getinfo(item['member']);assert z.file_size==item['uncompressed_bytes'] and z.compress_size==item['compressed_bytes']
 assert z.compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED);assert not (z.flag_bits&1)
 hdr=read(arch,z.header_offset,30);sig,*_=struct.unpack('<4s5H3I2H',hdr);assert sig==b'PK\x03\x04';nl,ex=struct.unpack_from('<2H',hdr,26)
 offset=z.header_offset+30+nl+ex
 nm=read(arch,z.header_offset+30,nl);assert nm.decode('utf-8' if z.flag_bits&2048 else 'cp437')==z.filename
 d=zlib.decompressobj(-15) if z.compress_type==zipfile.ZIP_DEFLATED else None
 sha=hashlib.sha256();crc=0;size=0
 target=dst/p(z.filename).name
 with target.open('xb')as f:
  for chunk in stream(arch,offset,z.compress_size):
   out=d.decompress(chunk) if d else chunk
   size+=len(out);assert size<=z.file_size
   sha.update(out);crc=zlib.crc32(out,crc);f.write(out)
  if d:
   out=d.flush();size+=len(out);assert size<=z.file_size
   sha.update(out);crc=zlib.crc32(out,crc);f.write(out);assert d.eof and not d.unused_data
 assert size==z.file_size and crc==z.CRC and sha.hexdigest()==item['expected_sha256'],(target,size,sha.hexdigest())
 print('ACTUAL_EXACT_INNER',target.name,size,sha.hexdigest(),flush=True)
for arch in info['archive_pins']:
 z=metadata(arch)
 for item in info['members']:
  if item['archive']==arch:materialize(item,z)
print('actual_inner_archive_hashes=1/1; exact original 13 raw parents must be checked separately')
RESTORE_EOF
cat > ReadExactStockAndStandardHeaderOnlyFA114Dec28.lean <<'HEADER_EOF'
import Lean.Environment
open Lean

def isRuntime (n:String):Bool :=
  ["Init","Lean","Std","Lake"].contains ((n.splitOn ".").head!)
def lines(s:String):List String := (s.splitOn "\n").filter (!·.isEmpty)
unsafe def main(args:List String):IO Unit:=do
  let [mode,roots,pathfile]:=args | throw <|IO.userError "mode roots path"
  unless mode=="frontier" || mode=="closure" do throw <|IO.userError "wrong mode"
  let paths:=((← IO.FS.readFile pathfile).trimAscii.toString.splitOn ":").map System.FilePath.mk
  let mut todo:=lines (← IO.FS.readFile roots)
  let mut visited:Std.HashSet String:={}
  while !todo.isEmpty do
    let n:=todo.head!;todo:=todo.tail!
    if visited.contains n then continue
    visited:=visited.insert n
    if isRuntime n then continue
    let f:=n.replace "." "/"++".olean"
    let mut chosen:Option System.FilePath:=none
    for d in paths do
      let p:=d/f
      if ← p.pathExists then
        chosen:=some p
        break
    match chosen with
    | none =>
      if mode=="frontier" then
        IO.println s!"STANDARD_FRONTIER\t{n}"
      else throw <|IO.userError s!"MISSING_EXACT_STANDARD_HEADER {n}"
    | some p =>
      let (md,reg)←readModuleData p
      let _:=reg
      let deps:=md.imports.toList.map fun q=>q.module.toString
      if mode=="closure" then
        IO.println s!"STANDARD_CLOSURE\t{n}"
      else
        IO.println s!"EXACT_STOCK_HEADER\t{n}\t{String.intercalate "," deps}"
      todo:=deps++todo
  IO.println s!"HEADER_ONLY_DONE {mode} {visited.size}"
HEADER_EOF
timeout 45 lean -j1 -M1800 -DwarningAsError=true -Ddebug.skipKernelTC=false ReadExactStockAndStandardHeaderOnlyFA114Dec28.lean 2>&1|tee header-generator-strict.log
timeout 120 python3 restore-stock134.py --actual-remote-recover|tee stock-archive-get.log
python3 - <<'UNPACK_STOCK'|tee stock-original-parents.log
import json,hashlib,pathlib,tarfile
pins=json.load(open('fa114-exact-stock134-pin.json'));m=pins['members'][0];a=pathlib.Path('selected-stock134-archive')/pathlib.Path(m['member']).name
H=lambda b:hashlib.sha256(b).hexdigest()
assert H(a.read_bytes())==m['expected_sha256'];out=pathlib.Path('stock134');out.mkdir()
with tarfile.open(a,mode='r:xz')as t:
 rows=[x.split('  ',1)for x in t.extractfile('SHA256SUMS').read().decode().splitlines()]
 assert {n for h,n in rows}==set(t.getnames())-{'SHA256SUMS'}
 assert all(H(t.extractfile(n).read())==h for h,n in rows)
 for n,v in pins['native_parents'].items():
  b=t.extractfile(v['member']).read();assert H(b)==v['sha256'] and len(b)==v['bytes'];(out/n).write_bytes(b)
 print('exact prior stock134 archive all members',len(rows),'13 original native raws',sum(v['bytes']for v in pins['native_parents'].values()),flush=True)
UNPACK_STOCK
printf '%s\n' U1AndFiniteGenuineSharedOriginalP71Scope134SelectedFromTheAuthenticDonorsDec26 > root-module.txt
printf '%s\n' "$W/stock134" > stock-path.txt
timeout 45 lean -j1 -M1800 --run ReadExactStockAndStandardHeaderOnlyFA114Dec28.lean frontier root-module.txt stock-path.txt |tee stock-header-frontier.log
grep -F 'HEADER_ONLY_DONE frontier' stock-header-frontier.log
python3 - <<'FRONTIER'
from pathlib import Path
s=Path('stock-header-frontier.log').read_text().splitlines()
rows=sorted(set(x.split('\t')[1]for x in s if x.startswith('STANDARD_FRONTIER\t')))
stock={x.split('\t')[1]for x in s if x.startswith('EXACT_STOCK_HEADER\t')}
assert len(stock)==13 and rows and all(x.split('.')[0] in {'Mathlib','Batteries','Aesop','Qq','ProofWidgets','Plausible','LeanSearchClient','ImportGraph','Cli'} for x in rows),rows
Path('standard-frontier.txt').write_text('\n'.join(rows)+'\n')
print('actual raw frontier',rows)
FRONTIER
# Reuse prior accepted immutable standard pin tables, no old research restore.
root=Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223
raw=https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research
get(){ timeout 120 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 110 "$1" -o "$2"; }
get "$raw/f0b3213c2e64d7192119f25475a0911adc86446d/$root/CI-REMOTE/u4-sharp-exact-capsule-data.tar.xz" original-standard-base.tar.xz
printf '%s  original-standard-base.tar.xz\n' 74a110762039a5e8835a6e8166e571cf9a9ebd4312777eb52825ac6e1f8151f1|sha256sum -c -
tar -xOJf original-standard-base.tar.xz ./standard-pins.tsv.gz > standard-pins.tsv.gz
printf '%s  standard-pins.tsv.gz\n' 7a0513aab66fd233cc5a57ec0d7d633f76bb08a9328da842eb67066682a3b34c|sha256sum -c -
mkdir delta-parts
while read -r part bytes sha;do
 get "$raw/224f9398b0feba52bce5ad7bc9f15879aad1bed0/$root/CI-REMOTE/$part" "delta-parts/$part"
 test "$(wc -c < "delta-parts/$part")" = "$bytes"
 printf '%s  delta-parts/%s\n' "$sha" "$part"|sha256sum -c -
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
cat delta-parts/* > original-standard-delta.tar.xz
printf '%s  original-standard-delta.tar.xz\n' b5ed166011aa6f91b8ed4f6b5a99f70790661a971f7aa0240afa80d92630c6e9|sha256sum -c -
tar -xOJf original-standard-delta.tar.xz new-8688-standard-facet-delta.tsv.gz > new-standard-pins.tsv.gz
printf '%s  new-standard-pins.tsv.gz\n' 4ab19a4fcedbbeed9bf53a7e9b940b7a486efb72027dbf31100722d3da9c7b07|sha256sum -c -
git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
timeout 150 git -C mathlib fetch --depth=1 origin "$ML"
git -C mathlib checkout --quiet --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = "$ML"
mapfile -t frontier < standard-frontier.txt
(
 cd mathlib
 printf '%s  %s\n' 1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03 lake-manifest.json 3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71 lean-toolchain|sha256sum -c -
 timeout 480 lake exe cache get "${frontier[@]}"
 git diff --exit-code -- lake-manifest.json lean-toolchain
)
LP=$(cd mathlib && lake env printenv LEAN_PATH);test -n "$LP";export STANDARD_LP="$LP:$W/lean-$LVER-linux/lib/lean"
printf '%s\n' "$STANDARD_LP" > standard-path.txt
timeout 180 lean -j1 -M2500 --run ReadExactStockAndStandardHeaderOnlyFA114Dec28.lean closure standard-frontier.txt standard-path.txt|tee standard-header-closure.log
grep -F 'HEADER_ONLY_DONE closure' standard-header-closure.log
python3 - <<'PIN_STANDARD'|tee selected-standard-proof-facets.log
from pathlib import Path
import gzip,hashlib,os
a={}
for fn in ('standard-pins.tsv.gz','new-standard-pins.tsv.gz'):
 for line in gzip.open(fn,'rt'):
  sha,sz,n=line.rstrip('\n').split('\t');assert n not in a;a[n]=(sha,int(sz))
assert len(a)==29238
mods={x.split('\t')[1]for x in Path('standard-header-closure.log').read_text().splitlines()if x.startswith('STANDARD_CLOSURE\t')}
paths=[Path(x)for x in os.environ['STANDARD_LP'].split(':')]
rows=[];total=0
for m in sorted(mods):
 for suff in ('','.private','.server'):
  n=m.replace('.','/')+'.olean'+suff
  assert n in a,('missing prior exact standard proof facet pin',n)
  h,size=a[n];p=next((q/n for q in paths if (q/n).is_file()),None)
  assert p and p.stat().st_size==size and hashlib.file_digest(p.open('rb'),'sha256').hexdigest()==h,n
  rows.append(f'{h}\t{size}\t{n}\n');total+=size
assert len(rows)==3*len(mods)
Path('selected-exact-standard-proof-facets.tsv').write_text(''.join(rows))
print('ACTUAL_SELECTED_STANDARD_PROOF_FACETS',len(rows),'MODULES',len(mods),'BYTES',total)
PIN_STANDARD
export LEAN_PATH="$W:$W/stock134:$STANDARD_LP" LEAN_KERNEL_PATH="$W:$W/stock134:$STANDARD_LP"
python3 - "$M" <<'SPLIT_EXACT'
import pathlib,re,json,hashlib,sys
m=sys.argv[1];s=pathlib.Path('Original116.lean').read_text()
assert hashlib.sha256(s.encode()).hexdigest()=='b7c9f862339e761b6bd21e14c4582cc7a8b2e35ed7e3d69235d2f62411bba815'
head=s[:s.index('theorem cut114_')];tail='end RectangularH3.Backwards107.YearEnd.RealHistoricalNativeAt114Dec28\n'
mid=s[len(head):s.rindex(tail)];groups=[x for x in re.split(r'(?=^theorem cut114_)',mid,flags=re.M)if x]
assert len(groups)==116 and head+''.join(groups)+tail==s
ns='RectangularH3.Backwards107.YearEnd.RealHistoricalNativeAt114Dec28.'
record=[];alltypes=[]
for i in range(4):
 n=m+'Part'+str(i+1);g=groups[29*i:29*(i+1)];body=head+''.join(g)+tail
 pathlib.Path(n+'.lean').write_text(body)
 names=[]
 for x in g:
  h=re.match(r'^theorem (cut114_\d+):\s*([^\n]+):=by',x);assert h
  names.append((ns+h[1],h[2]))
 audit='import '+n+'\n'+''.join(f'example : {ty} := {nm}\n#print axioms {nm}\n'for nm,ty in names)
 pathlib.Path('Audit'+n+'.lean').write_text(audit)
 pathlib.Path(n+'.names').write_text(''.join(nm+'\n'for nm,_ in names))
 alltypes+=names;record.append({'module':n,'count':len(names),'first':names[0][0],'last':names[-1][0],'source_sha':hashlib.sha256(body.encode()).hexdigest()})
assert len(set(nm for nm,_ in alltypes))==116
pathlib.Path('FA114-exact-split-plan.json').write_text(json.dumps({'original_source_sha':'b7c9f862339e761b6bd21e14c4582cc7a8b2e35ed7e3d69235d2f62411bba815','proof_bodies_and_types_unchanged':True,'shards':record},indent=2)+'\n')
pathlib.Path(m+'.lean').write_text(''.join('import '+v['module']+'\n'for v in record))
pathlib.Path('Audit'+m+'.lean').write_text('import '+m+'\n'+''.join(f'example : {ty} := {nm}\n#print axioms {nm}\n'for nm,ty in alltypes))
pathlib.Path(m+'.names').write_text(''.join(nm+'\n'for nm,_ in alltypes))
SPLIT_EXACT
cat > audit-named-axioms.py <<'AUDIT_STD'
import re,sys,pathlib,json
f=pathlib.Path(sys.argv[1]);names=pathlib.Path(sys.argv[2]).read_text().splitlines();s=f.read_text()
rows=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",s,re.M)
assert len(rows)==len(names) and set(n for n,_ in rows)==set(names),rows
assert all(not(set(a.replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'})for _,a in rows)
assert 'sorryAx' not in s and 'error:' not in s
f.with_suffix('.json').write_text(json.dumps(dict(verified_exact_named_axioms=rows),indent=2)+'\n')
AUDIT_STD
pack_files() {
 local name="$1";shift
 sha256sum "$@" > SHA256SUMS;sha256sum -c SHA256SUMS
 tar -cJf "$name" -- "$@" SHA256SUMS
 emit_verified_return "$name" "$name"
}
envfile=H3-FA114-Actual-Original-Stock134-And-Exact-Selected-Standard-Proof-Facets-Environment-Receipt-Dec28.tar.xz
pack_files "$envfile" Original116.lean FA114-exact-split-plan.json fa114-exact-stock134-pin.json restore-stock134.py ReadExactStockAndStandardHeaderOnlyFA114Dec28.lean header-generator-strict.log stock-archive-get.log stock-original-parents.log stock-header-frontier.log standard-frontier.txt standard-header-closure.log selected-exact-standard-proof-facets.tsv selected-standard-proof-facets.log fixed-pins.log lean.version runtime-check.log
sha256sum "$envfile" > exact-environment-receipt.sha256
run_shard() {
 local m="$1"
 /usr/bin/time -f 'strict_s=%e peak_rss_kib=%M exit=%x' -o "$m.strict.metrics" timeout 150 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$m.olean" "$m.lean" > "$m.strict.log" 2>&1 || { tail -120 "$m.strict.log";return 1; }
 test -s "$m.olean" || return 1
 /usr/bin/time -f 'exact_type_s=%e peak_rss_kib=%M exit=%x' -o "$m.type.metrics" timeout 120 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "Audit$m.lean" > "$m.type-axioms.log" 2>&1 || { tail -120 "$m.type-axioms.log";return 2; }
 python3 audit-named-axioms.py "$m.type-axioms.log" "$m.names" || return 3
 /usr/bin/time -f 'independent_K_s=%e peak_rss_kib=%M exit=%x' -o "$m.K.metrics" timeout 120 leanchecker -v "$m" > "$m.K.log" 2>&1 || { tail -100 "$m.K.log";return 4; }
 grep -Fx "replaying $m" "$m.K.log" || return 5
 if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' "$m.strict.log" "$m.type-axioms.log" "$m.K.log";then return 6;fi
}
ok=0
for i in 1 2 3 4;do
 n="$M""Part$i"
 if run_shard "$n";then
  printf 'exact_29_original_FA114_only; strict/type/std3/independent_K; no_whole_W_or_cut\n' > "$n.accepted"
  pack_files "H3-FA114-Actual-Original-Historical-Literals-Part$i-Exact-29-Strict-Type-Independent-K-Dec28.tar.xz" "$n.lean" "$n.olean" "Audit$n.lean" "$n.names" "$n.strict.log" "$n.strict.metrics" "$n.type-axioms.log" "$n.type-axioms.json" "$n.type.metrics" "$n.K.log" "$n.K.metrics" "$n.accepted" exact-environment-receipt.sha256 FA114-exact-split-plan.json
  ok=$((ok+1))
 else
  printf 'FA114_SHARD_NOT_ACCEPTED %s\n' "$n"
 fi
done
printf 'ACTUAL_FA114_LITERAL_SHARDS_ACCEPTED %s/4\n' "$ok"
test "$ok" = 4
run_shard "$M"
sha256sum "$M"Part[1-4].olean > exact-four-shards.sha256
printf 'FA114_original_116_literal_gates=accepted; each_disjoint_29_actual_strict_exact_type_std3_independent_K; whole_W193_not_claimed; no_cut; FA120_not_touched\n' > aggregate-acceptance.log
pack_files H3-FA114-All-116-Actual-Original-Literal-Historical-Nonhits-Exact-Import-Aggregate-Dec28.tar.xz "$M.lean" "$M.olean" "Audit$M.lean" "$M.names" "$M.strict.log" "$M.strict.metrics" "$M.type-axioms.log" "$M.type-axioms.json" "$M.type.metrics" "$M.K.log" "$M.K.metrics" exact-four-shards.sha256 exact-environment-receipt.sha256 aggregate-acceptance.log FA114-exact-split-plan.json
