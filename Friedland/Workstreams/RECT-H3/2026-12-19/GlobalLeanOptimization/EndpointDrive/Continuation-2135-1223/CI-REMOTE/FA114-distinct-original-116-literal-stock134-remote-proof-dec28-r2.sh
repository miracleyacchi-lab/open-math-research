#!/usr/bin/env bash
# FA114 (14,15,32;r114) distinct original 116 literal historical gates only.
# Actual original stock134 narrow parent. No FA120 work, no GridSpan or cut.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fa114-original-116-literal-stock134-r2-dec28'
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



cat > original-environment-pin.json <<'ENV_PIN'
{
  "commit": "4ab2d78faf02e4627508f996955e2606dc140214",
  "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161624949905-H3-FA114-Actual-Original-Stock134-And-Exact-Selected-Standard-Proof-Facets-Environment-Receipt-Dec28.tar.xz.b64.txt",
  "archive_bytes": 277508,
  "archive_sha": "e034cae5817ced609252cfe74a1bf1adfb5c57da58b9bd758fd87da0184d8a77",
  "members": 16,
  "stock_count": 13,
  "standard_frontier_count": 10,
  "proof_facet_count": 6210,
  "proof_facet_sha": "1d940a1d507149b7112ebf84db27c29d7c44327e555b74c8e88abec298556bb8",
  "proof_facet_bytes": 1380496512
}
ENV_PIN
cat > Corrected116.lean <<'CORRECTED_EOF'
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
  unfold RectangularH3.Backwards107.thirdG9PureHitNext
  decide +kernel
theorem cut114_7: ¬RectangularH3.Backwards107.thirdArchiveBinaryHitNext 14 15 32:=by
  unfold RectangularH3.Backwards107.thirdArchiveBinaryHitNext
  decide +kernel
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
  intro h; unfold RectangularH3.Backwards107.centeredSevenPairedHit0115 at h; omega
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
  have p := h.1
  unfold RectangularH3.Backwards107.sharedSpineCase3aHighHit0848 at p
  exact absurd p.2.2 (by decide +kernel)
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
  intro h; unfold RectangularH3.Backwards107.higherWideSqrtHit1828 at h; omega
theorem cut114_40: ¬RectangularH3.Backwards107.sharedSpineCase3aHighHit0848 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.sharedSpineCase3aHighHit0848 at h
  exact absurd h.2.2 (by decide +kernel)
theorem cut114_41: ¬RectangularH3.Backwards107.higherStaticBudgetHit2018 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.higherStaticBudgetHit2018 at h
  obtain ⟨k,n,B,hk,hb,_,_,_,_,hhi,_⟩:=h
  have e:RectangularH3.deficit 14 15 32=96:=by decide +kernel
  rw [e] at hhi
  omega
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
  intro h; unfold RectangularH3.Backwards107.balancedQuotaHit2232 at h; omega
theorem cut114_46: ¬RectangularH3.Backwards107.d8PaperHit2232 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.d8PaperHit2232 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_47: ¬RectangularH3.Backwards107.adaptiveBalancedQuotaHit2258 14 15 32:=by
  intro h; unfold RectangularH3.Backwards107.adaptiveBalancedQuotaHit2258 at h; omega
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
  unfold RectangularH3.Backwards107.d2Literal458Hit2342
  decide +kernel
theorem cut114_54: ¬RectangularH3.Backwards107.d2FirstPressureHit0005 14 15 32:=by
  unfold RectangularH3.Backwards107.d2FirstPressureHit0005
  decide +kernel
theorem cut114_55: ¬RectangularH3.Backwards107.d2SixElevenHit0005 14 15 32:=by
  unfold RectangularH3.Backwards107.d2SixElevenHit0005
  decide +kernel
theorem cut114_56: ¬RectangularH3.Backwards107.fixedBandHit0027 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.fixedBandHit0027 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_57: ¬RectangularH3.Backwards107.fixedG29Hit0203 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.fixedG29Hit0203 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_58: ¬RectangularH3.Backwards107.fixedD242566Hit0203 14 15 32:=by
  unfold RectangularH3.Backwards107.fixedD242566Hit0203
  decide +kernel
theorem cut114_59: ¬RectangularH3.Backwards107.fixedD242772Hit0203 14 15 32:=by
  unfold RectangularH3.Backwards107.fixedD242772Hit0203
  decide +kernel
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
  unfold RectangularH3.Backwards107.centered157Hit1818
  decide +kernel
theorem cut114_64: ¬RectangularH3.Backwards107.centeredPureQuotaPairHit1858 14 15 32:=by
  unfold RectangularH3.Backwards107.centeredPureQuotaPairHit1858
  decide +kernel
theorem cut114_65: ¬RectangularH3.Backwards107.evenPureQuotaHit1858 14 15 32:=by
  rintro ⟨n,m0,m1,q0,q1,dim,quota⟩
  have fix:n=7:=by omega
  subst n
  have room : 7*(m0+m1)=114 := quota.2
  omega
theorem cut114_67: ¬RectangularH3.Backwards107.firstAxis447Hit1858 14 15 32:=by
  unfold RectangularH3.Backwards107.firstAxis447Hit1858
  decide +kernel
theorem cut114_68: ¬RectangularH3.Backwards107.firstAxis469Hit2033 14 15 32:=by
  unfold RectangularH3.Backwards107.firstAxis469Hit2033
  decide +kernel
theorem cut114_69: ¬RectangularH3.Backwards107.firstAxis7ShortShiftHit2033 14 15 32:=by
  intro h; unfold RectangularH3.Backwards107.firstAxis7ShortShiftHit2033 at h; omega
theorem cut114_70: ¬RectangularH3.Backwards107.evenShortShiftHit2033 14 15 32:=by
  intro h; unfold RectangularH3.Backwards107.evenShortShiftHit2033 at h; omega
theorem cut114_71: ¬RectangularH3.Backwards107.evenT2ShiftHit2113 14 15 32:=by
  intro h; unfold RectangularH3.Backwards107.evenT2ShiftHit2113 at h; omega
theorem cut114_72: ¬RectangularH3.Backwards107.firstAxis556Hit2113 14 15 32:=by
  unfold RectangularH3.Backwards107.firstAxis556Hit2113
  decide +kernel
theorem cut114_73: ¬RectangularH3.Backwards107.odd7ShortShiftHit2113 14 15 32:=by
  intro h; unfold RectangularH3.Backwards107.odd7ShortShiftHit2113 at h; omega
theorem cut114_74: ¬RectangularH3.Backwards107.firstAxis9BelowSplitHit2113 14 15 32:=by
  intro h; unfold RectangularH3.Backwards107.firstAxis9BelowSplitHit2113 at h; omega
theorem cut114_75: ¬RectangularH3.Backwards107.firstAxis10BelowSplitHit2113 14 15 32:=by
  intro h; unfold RectangularH3.Backwards107.firstAxis10BelowSplitHit2113 at h; omega
theorem cut114_76: ¬RectangularH3.Backwards107.belowQSymbolicHit2159 14 15 32:=by
  intro h; unfold RectangularH3.Backwards107.belowQSymbolicHit2159 at h; omega
theorem cut114_77: ¬RectangularH3.Backwards107.odd6ShortShiftHit2159 14 15 32:=by
  intro h; unfold RectangularH3.Backwards107.odd6ShortShiftHit2159 at h; omega
theorem cut114_78: ¬RectangularH3.Backwards107.oddShortTailHit2159 14 15 32:=by
  intro h; unfold RectangularH3.Backwards107.oddShortTailHit2159 at h; omega
theorem cut114_79: ¬RectangularH3.Backwards107.oddFourShortShiftHit2159 14 15 32:=by
  intro h; unfold RectangularH3.Backwards107.oddFourShortShiftHit2159 at h; omega
theorem cut114_80: ¬RectangularH3.Backwards107.fourShortShiftHit2253 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.fourShortShiftHit2253 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_81: ¬RectangularH3.Backwards107.belowTwoSymbolicHit2253 14 15 32:=by
  intro h; unfold RectangularH3.Backwards107.belowTwoSymbolicHit2253 at h; omega
theorem cut114_82: ¬RectangularH3.Backwards107.odd5ShortShiftHit2253 14 15 32:=by
  intro h; unfold RectangularH3.Backwards107.odd5ShortShiftHit2253 at h; omega
theorem cut114_83: ¬RectangularH3.Backwards107.belowThree15Hit2333 14 15 32:=by
  intro h; unfold RectangularH3.Backwards107.belowThree15Hit2333 at h; omega
theorem cut114_84: ¬RectangularH3.Backwards107.oddT2Residual6713Hit2253 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.oddT2Residual6713Hit2253 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_85: ¬RectangularH3.Backwards107.oddSevenT4Hit2333 14 15 32:=by
  intro h; unfold RectangularH3.Backwards107.oddSevenT4Hit2333 at h; omega
theorem cut114_86: ¬RectangularH3.Backwards107.firstAxis557Hit0058 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.firstAxis557Hit0058 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_87: ¬RectangularH3.Backwards107.evenSmallShortHit0058 14 15 32:=by
  intro h; unfold RectangularH3.Backwards107.evenSmallShortHit0058 at h; omega
theorem cut114_88: ¬RectangularH3.Backwards107.evenOwnerTwoAltHit0143 14 15 32:=by
  intro h; unfold RectangularH3.Backwards107.evenOwnerTwoAltHit0143 at h; omega
theorem cut114_89: ¬RectangularH3.Backwards107.lowerOddBoundaryHit0225 14 15 32:=by
  intro h; unfold RectangularH3.Backwards107.lowerOddBoundaryHit0225 at h; omega
theorem cut114_90: ¬RectangularH3.Backwards107.noncyclic7914Hit0258 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.noncyclic7914Hit0258 at h
  exact absurd h.1 (by decide +kernel)
theorem cut114_94: ¬RectangularH3.Backwards107.fiveBottomOddHit0411 14 15 32:=by
  intro h; unfold RectangularH3.Backwards107.fiveBottomOddHit0411 at h; omega
theorem cut114_95: ¬RectangularH3.Backwards107.fiveBottomEvenHit0411 14 15 32:=by
  intro h; unfold RectangularH3.Backwards107.fiveBottomEvenHit0411 at h; omega
theorem cut114_96: ¬RectangularH3.Backwards107.fiveGapTwoOddHit0534 14 15 32:=by
  intro h; unfold RectangularH3.Backwards107.fiveGapTwoOddHit0534 at h; omega
theorem cut114_97: ¬RectangularH3.Backwards107.thirdG9FullRankTopHit0615 14 15 32:=by
  rintro ⟨_,_,t,h1,h2,h3,_⟩
  have fix:t=6:=by omega
  subst t
  exact absurd h3 (by decide +kernel)
theorem cut114_98: ¬RectangularH3.Backwards107.fiveGapTwoEvenHit0615 14 15 32:=by
  intro h; unfold RectangularH3.Backwards107.fiveGapTwoEvenHit0615 at h; omega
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
  unfold RectangularH3.Backwards107.generalFirstExcessAllHit1059
  decide +kernel
theorem cut114_109: ¬RectangularH3.Backwards107.balancedVariableHit1059 14 15 32:=by
  intro h
  unfold RectangularH3.Backwards107.balancedVariableHit1059 at h
  obtain ⟨m,p,t,_,_,ht,_,hc,_⟩:=h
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
CORRECTED_EOF
printf '%s  Corrected116.lean\n' 049315bd0430df9d045b00b2504d5972db962d64ca79d4dd9c54c6ea4a160dd5|sha256sum -c -
cat > corrected-source-diagnostic-ledger.json <<'ERROR_LEDGER'
{
  "prior_job": 161624949905,
  "actual_decl_shards_previously_accepted": 0,
  "types_unchanged": true,
  "observed_errors": [
    {
      "shard": 1,
      "line": 29,
      "th": "cut114_6",
      "err": "failed to synthesize",
      "stmt": "theorem cut114_6: ¬RectangularH3.Backwards107.thirdG9PureHitNext 14 15 32:=by"
    },
    {
      "shard": 1,
      "line": 33,
      "th": "cut114_7",
      "err": "failed to synthesize",
      "stmt": "theorem cut114_7: ¬RectangularH3.Backwards107.thirdArchiveBinaryHitNext 14 15 32:=by"
    },
    {
      "shard": 1,
      "line": 81,
      "th": "cut114_19",
      "err": "Unused tactic linter: `decide +kernel` does nothing",
      "stmt": "theorem cut114_19: ¬RectangularH3.Backwards107.centeredSevenPairedHit0115 14 15 32:=by"
    },
    {
      "shard": 1,
      "line": 121,
      "th": "cut114_32",
      "err": "failed to synthesize",
      "stmt": "theorem cut114_32: ¬RectangularH3.Backwards107.sharedSpineCase3aHighIntegerHit0941 14 15 32:=by"
    },
    {
      "shard": 2,
      "line": 33,
      "th": "cut114_39",
      "err": "Unused tactic linter: `decide +kernel` does nothing",
      "stmt": "theorem cut114_39: ¬RectangularH3.Backwards107.higherWideSqrtHit1828 14 15 32:=by"
    },
    {
      "shard": 2,
      "line": 41,
      "th": "cut114_41",
      "err": "failed to synthesize",
      "stmt": "theorem cut114_41: ¬RectangularH3.Backwards107.higherStaticBudgetHit2018 14 15 32:=by"
    },
    {
      "shard": 2,
      "line": 57,
      "th": "cut114_45",
      "err": "Unused tactic linter: `decide +kernel` does nothing",
      "stmt": "theorem cut114_45: ¬RectangularH3.Backwards107.balancedQuotaHit2232 14 15 32:=by"
    },
    {
      "shard": 2,
      "line": 65,
      "th": "cut114_47",
      "err": "Unused tactic linter: `decide +kernel` does nothing",
      "stmt": "theorem cut114_47: ¬RectangularH3.Backwards107.adaptiveBalancedQuotaHit2258 14 15 32:=by"
    },
    {
      "shard": 2,
      "line": 80,
      "th": "cut114_53",
      "err": "failed to synthesize",
      "stmt": "theorem cut114_53: ¬RectangularH3.Backwards107.d2Literal458Hit2342 14 15 32:=by"
    },
    {
      "shard": 2,
      "line": 84,
      "th": "cut114_54",
      "err": "failed to synthesize",
      "stmt": "theorem cut114_54: ¬RectangularH3.Backwards107.d2FirstPressureHit0005 14 15 32:=by"
    },
    {
      "shard": 2,
      "line": 88,
      "th": "cut114_55",
      "err": "failed to synthesize",
      "stmt": "theorem cut114_55: ¬RectangularH3.Backwards107.d2SixElevenHit0005 14 15 32:=by"
    },
    {
      "shard": 2,
      "line": 100,
      "th": "cut114_58",
      "err": "failed to synthesize",
      "stmt": "theorem cut114_58: ¬RectangularH3.Backwards107.fixedD242566Hit0203 14 15 32:=by"
    },
    {
      "shard": 2,
      "line": 104,
      "th": "cut114_59",
      "err": "failed to synthesize",
      "stmt": "theorem cut114_59: ¬RectangularH3.Backwards107.fixedD242772Hit0203 14 15 32:=by"
    },
    {
      "shard": 2,
      "line": 123,
      "th": "cut114_63",
      "err": "failed to synthesize",
      "stmt": "theorem cut114_63: ¬RectangularH3.Backwards107.centered157Hit1818 14 15 32:=by"
    },
    {
      "shard": 2,
      "line": 127,
      "th": "cut114_64",
      "err": "failed to synthesize",
      "stmt": "theorem cut114_64: ¬RectangularH3.Backwards107.centeredPureQuotaPairHit1858 14 15 32:=by"
    },
    {
      "shard": 3,
      "line": 15,
      "th": "cut114_67",
      "err": "failed to synthesize",
      "stmt": "theorem cut114_67: ¬RectangularH3.Backwards107.firstAxis447Hit1858 14 15 32:=by"
    },
    {
      "shard": 3,
      "line": 19,
      "th": "cut114_68",
      "err": "failed to synthesize",
      "stmt": "theorem cut114_68: ¬RectangularH3.Backwards107.firstAxis469Hit2033 14 15 32:=by"
    },
    {
      "shard": 3,
      "line": 23,
      "th": "cut114_69",
      "err": "Unused tactic linter: `decide +kernel` does nothing",
      "stmt": "theorem cut114_69: ¬RectangularH3.Backwards107.firstAxis7ShortShiftHit2033 14 15 32:=by"
    },
    {
      "shard": 3,
      "line": 27,
      "th": "cut114_70",
      "err": "Unused tactic linter: `decide +kernel` does nothing",
      "stmt": "theorem cut114_70: ¬RectangularH3.Backwards107.evenShortShiftHit2033 14 15 32:=by"
    },
    {
      "shard": 3,
      "line": 31,
      "th": "cut114_71",
      "err": "Unused tactic linter: `decide +kernel` does nothing",
      "stmt": "theorem cut114_71: ¬RectangularH3.Backwards107.evenT2ShiftHit2113 14 15 32:=by"
    },
    {
      "shard": 3,
      "line": 35,
      "th": "cut114_72",
      "err": "failed to synthesize",
      "stmt": "theorem cut114_72: ¬RectangularH3.Backwards107.firstAxis556Hit2113 14 15 32:=by"
    },
    {
      "shard": 3,
      "line": 39,
      "th": "cut114_73",
      "err": "Unused tactic linter: `decide +kernel` does nothing",
      "stmt": "theorem cut114_73: ¬RectangularH3.Backwards107.odd7ShortShiftHit2113 14 15 32:=by"
    },
    {
      "shard": 3,
      "line": 43,
      "th": "cut114_74",
      "err": "Unused tactic linter: `decide +kernel` does nothing",
      "stmt": "theorem cut114_74: ¬RectangularH3.Backwards107.firstAxis9BelowSplitHit2113 14 15 32:=by"
    },
    {
      "shard": 3,
      "line": 47,
      "th": "cut114_75",
      "err": "Unused tactic linter: `decide +kernel` does nothing",
      "stmt": "theorem cut114_75: ¬RectangularH3.Backwards107.firstAxis10BelowSplitHit2113 14 15 32:=by"
    },
    {
      "shard": 3,
      "line": 51,
      "th": "cut114_76",
      "err": "Unused tactic linter: `decide +kernel` does nothing",
      "stmt": "theorem cut114_76: ¬RectangularH3.Backwards107.belowQSymbolicHit2159 14 15 32:=by"
    },
    {
      "shard": 3,
      "line": 55,
      "th": "cut114_77",
      "err": "Unused tactic linter: `decide +kernel` does nothing",
      "stmt": "theorem cut114_77: ¬RectangularH3.Backwards107.odd6ShortShiftHit2159 14 15 32:=by"
    },
    {
      "shard": 3,
      "line": 59,
      "th": "cut114_78",
      "err": "Unused tactic linter: `decide +kernel` does nothing",
      "stmt": "theorem cut114_78: ¬RectangularH3.Backwards107.oddShortTailHit2159 14 15 32:=by"
    },
    {
      "shard": 3,
      "line": 63,
      "th": "cut114_79",
      "err": "Unused tactic linter: `decide +kernel` does nothing",
      "stmt": "theorem cut114_79: ¬RectangularH3.Backwards107.oddFourShortShiftHit2159 14 15 32:=by"
    },
    {
      "shard": 3,
      "line": 71,
      "th": "cut114_81",
      "err": "Unused tactic linter: `decide +kernel` does nothing",
      "stmt": "theorem cut114_81: ¬RectangularH3.Backwards107.belowTwoSymbolicHit2253 14 15 32:=by"
    },
    {
      "shard": 3,
      "line": 75,
      "th": "cut114_82",
      "err": "Unused tactic linter: `decide +kernel` does nothing",
      "stmt": "theorem cut114_82: ¬RectangularH3.Backwards107.odd5ShortShiftHit2253 14 15 32:=by"
    },
    {
      "shard": 3,
      "line": 79,
      "th": "cut114_83",
      "err": "Unused tactic linter: `decide +kernel` does nothing",
      "stmt": "theorem cut114_83: ¬RectangularH3.Backwards107.belowThree15Hit2333 14 15 32:=by"
    },
    {
      "shard": 3,
      "line": 87,
      "th": "cut114_85",
      "err": "Unused tactic linter: `decide +kernel` does nothing",
      "stmt": "theorem cut114_85: ¬RectangularH3.Backwards107.oddSevenT4Hit2333 14 15 32:=by"
    },
    {
      "shard": 3,
      "line": 95,
      "th": "cut114_87",
      "err": "Unused tactic linter: `decide +kernel` does nothing",
      "stmt": "theorem cut114_87: ¬RectangularH3.Backwards107.evenSmallShortHit0058 14 15 32:=by"
    },
    {
      "shard": 3,
      "line": 99,
      "th": "cut114_88",
      "err": "Unused tactic linter: `decide +kernel` does nothing",
      "stmt": "theorem cut114_88: ¬RectangularH3.Backwards107.evenOwnerTwoAltHit0143 14 15 32:=by"
    },
    {
      "shard": 3,
      "line": 103,
      "th": "cut114_89",
      "err": "Unused tactic linter: `decide +kernel` does nothing",
      "stmt": "theorem cut114_89: ¬RectangularH3.Backwards107.lowerOddBoundaryHit0225 14 15 32:=by"
    },
    {
      "shard": 3,
      "line": 111,
      "th": "cut114_94",
      "err": "Unused tactic linter: `decide +kernel` does nothing",
      "stmt": "theorem cut114_94: ¬RectangularH3.Backwards107.fiveBottomOddHit0411 14 15 32:=by"
    },
    {
      "shard": 3,
      "line": 115,
      "th": "cut114_95",
      "err": "Unused tactic linter: `decide +kernel` does nothing",
      "stmt": "theorem cut114_95: ¬RectangularH3.Backwards107.fiveBottomEvenHit0411 14 15 32:=by"
    },
    {
      "shard": 3,
      "line": 119,
      "th": "cut114_96",
      "err": "Unused tactic linter: `decide +kernel` does nothing",
      "stmt": "theorem cut114_96: ¬RectangularH3.Backwards107.fiveGapTwoOddHit0534 14 15 32:=by"
    },
    {
      "shard": 4,
      "line": 9,
      "th": "cut114_98",
      "err": "Unused tactic linter: `decide +kernel` does nothing",
      "stmt": "theorem cut114_98: ¬RectangularH3.Backwards107.fiveGapTwoEvenHit0615 14 15 32:=by"
    },
    {
      "shard": 4,
      "line": 49,
      "th": "cut114_108",
      "err": "failed to synthesize",
      "stmt": "theorem cut114_108: ¬RectangularH3.Backwards107.generalFirstExcessAllHit1059 14 15 32:=by"
    },
    {
      "shard": 4,
      "line": 53,
      "th": "cut114_109",
      "err": "`simp` made no progress",
      "stmt": "theorem cut114_109: ¬RectangularH3.Backwards107.balancedVariableHit1059 14 15 32:=by"
    }
  ],
  "correction": "25 dead fallback tactics removed; 13 original closed literal Eq/Or/deficit predicates explicitly unfolded to their native kernel decidable formula; #32 exact nested sharedSpine 2E≤3b, #41 exact higher B+k=15/E≤3B, #109 exact t≥6 versus c=L+t. No FA120."
}
ERROR_LEDGER
python3 - <<'FETCH_ENV'|tee environment-retrieval.log
from pathlib import Path
import json,urllib.request,hashlib,base64,io,tarfile
p=json.load(open('original-environment-pin.json'));H=lambda b:hashlib.sha256(b).hexdigest();url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+p['commit']+'/'+p['path']
with urllib.request.urlopen(urllib.request.Request(url,headers={'User-Agent':'H3 distinct FA114 actual prior environment receipt'}),timeout=60)as r:
 assert r.status==200;txt=r.read(500000);assert len(txt)<500000
b=base64.b64decode(b''.join(txt.split()),validate=True);assert len(b)==p['archive_bytes'] and H(b)==p['archive_sha']
with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz')as t:
 rs=[x.split('  ',1)for x in t.extractfile('SHA256SUMS').read().decode().splitlines()]
 assert len(rs)==p['members'] and {n for h,n in rs}==set(t.getnames())-{'SHA256SUMS'}
 fs={n:t.extractfile(n).read()for h,n in rs};assert all(H(fs[n])==h for h,n in rs)
 for n in ['Original116.lean','fa114-exact-stock134-pin.json','restore-stock134.py','standard-frontier.txt','selected-exact-standard-proof-facets.tsv']:
  Path(n).write_bytes(fs[n])
 assert H(fs['selected-exact-standard-proof-facets.tsv'])==p['proof_facet_sha']
 assert len(fs['standard-frontier.txt'].decode().splitlines())==10
 assert len(fs['selected-exact-standard-proof-facets.tsv'].decode().splitlines())==6210
 print('Actual prior immutable environment exact 16/16; not repeating metadata scan')
FETCH_ENV
timeout 120 python3 restore-stock134.py --actual-remote-recover|tee stock-archive-get.log
python3 - <<'UNPACK_STOCK'|tee stock-original-parents.log
import json,hashlib,pathlib,tarfile
pins=json.load(open('fa114-exact-stock134-pin.json'));m=pins['members'][0];a=pathlib.Path('selected-stock134-archive')/pathlib.Path(m['member']).name
H=lambda b:hashlib.sha256(b).hexdigest()
assert H(a.read_bytes())==m['expected_sha256'];out=pathlib.Path('stock134');out.mkdir()
with tarfile.open(a,mode='r:xz')as t:
 rows=[x.split('  ',1)for x in t.extractfile('SHA256SUMS').read().decode().splitlines()]
 assert len(rows)==95 and {n for h,n in rows}==set(t.getnames())-{'SHA256SUMS'}
 assert all(H(t.extractfile(n).read())==h for h,n in rows)
 for n,v in pins['native_parents'].items():
  b=t.extractfile(v['member']).read();assert H(b)==v['sha256'] and len(b)==v['bytes'];(out/n).write_bytes(b)
 print('exact prior stock134 archive all members',len(rows),'13 original native raws',sum(v['bytes']for v in pins['native_parents'].values()),flush=True)
UNPACK_STOCK
git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
timeout 150 git -C mathlib fetch --depth=1 origin "$ML"
git -C mathlib checkout --quiet --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = "$ML"
mapfile -t frontier < standard-frontier.txt;test "${#frontier[@]}" = 10
(
 cd mathlib
 printf '%s  %s\n' 1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03 lake-manifest.json 3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71 lean-toolchain|sha256sum -c -
 timeout 480 lake exe cache get "${frontier[@]}"
 git diff --exit-code -- lake-manifest.json lean-toolchain
)
LP=$(cd mathlib && lake env printenv LEAN_PATH);test -n "$LP";export STANDARD_LP="$LP:$W/lean-$LVER-linux/lib/lean"
python3 - <<'VERIFY_STD'|tee verified-standard-actual-readback.log
from pathlib import Path
import hashlib,os
p=Path('selected-exact-standard-proof-facets.tsv');d=p.read_bytes();assert hashlib.sha256(d).hexdigest()=='1d940a1d507149b7112ebf84db27c29d7c44327e555b74c8e88abec298556bb8'
rows=d.decode().splitlines();assert len(rows)==6210 and len({x.split('\t')[2]for x in rows})==6210
paths=[Path(x)for x in os.environ['STANDARD_LP'].split(':')];total=0
for row in rows:
 h,sz,n=row.split('\t');p=next((q/n for q in paths if(q/n).is_file()),None)
 assert p and p.stat().st_size==int(sz) and hashlib.file_digest(p.open('rb'),'sha256').hexdigest()==h,n
 total+=int(sz)
assert total==1380496512
print('Fresh actual prior exact 6210 standard proof facet bytes and hashes, no repeated metadata scan',total)
VERIFY_STD
export LEAN_PATH="$W:$W/stock134:$STANDARD_LP" LEAN_KERNEL_PATH="$W:$W/stock134:$STANDARD_LP"
python3 - "$M" <<'SPLIT_EXACT'
import pathlib,re,json,hashlib,sys
m=sys.argv[1];old=pathlib.Path('Original116.lean').read_text();s=pathlib.Path('Corrected116.lean').read_text()
assert hashlib.sha256(old.encode()).hexdigest()=='b7c9f862339e761b6bd21e14c4582cc7a8b2e35ed7e3d69235d2f62411bba815'
assert hashlib.sha256(s.encode()).hexdigest()=='049315bd0430df9d045b00b2504d5972db962d64ca79d4dd9c54c6ea4a160dd5'
assert re.findall(r'^theorem cut114_.*:=by',old,re.M)==re.findall(r'^theorem cut114_.*:=by',s,re.M)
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
pathlib.Path('FA114-exact-split-plan.json').write_text(json.dumps({'original_source_sha':'b7c9f862339e761b6bd21e14c4582cc7a8b2e35ed7e3d69235d2f62411bba815','types_unchanged':True,'observed_diagnostics_repaired':41,'corrected_source_sha':'049315bd0430df9d045b00b2504d5972db962d64ca79d4dd9c54c6ea4a160dd5','shards':record},indent=2)+'\n')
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
printf '%s  %s\n' e034cae5817ced609252cfe74a1bf1adfb5c57da58b9bd758fd87da0184d8a77 H3-FA114-Actual-Original-Stock134-And-Exact-Selected-Standard-Proof-Facets-Environment-Receipt-Dec28.tar.xz > exact-environment-receipt.sha256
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
  pack_files "H3-FA114-Actual-Original-Historical-Literals-Part$i-Exact-29-Strict-Type-Independent-K-Dec28R2.tar.xz" "$n.lean" "$n.olean" "Audit$n.lean" "$n.names" "$n.strict.log" "$n.strict.metrics" "$n.type-axioms.log" "$n.type-axioms.json" "$n.type.metrics" "$n.K.log" "$n.K.metrics" "$n.accepted" exact-environment-receipt.sha256 FA114-exact-split-plan.json corrected-source-diagnostic-ledger.json verified-standard-actual-readback.log original-environment-pin.json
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
pack_files H3-FA114-All-116-Actual-Original-Literal-Historical-Nonhits-Exact-Import-Aggregate-Dec28R2.tar.xz "$M.lean" "$M.olean" "Audit$M.lean" "$M.names" "$M.strict.log" "$M.strict.metrics" "$M.type-axioms.log" "$M.type-axioms.json" "$M.type.metrics" "$M.K.log" "$M.K.metrics" exact-four-shards.sha256 exact-environment-receipt.sha256 aggregate-acceptance.log FA114-exact-split-plan.json
