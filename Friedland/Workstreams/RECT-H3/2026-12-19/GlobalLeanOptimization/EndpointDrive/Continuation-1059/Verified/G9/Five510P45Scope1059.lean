import FiveGap5ScopeGrouped1059
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let paths := [
    "/workspace/scratch/2ad3bf610b58/h3-small-1015/Stage/Five510P1104Live1015.olean",
    "/workspace/scratch/2ad3bf610b58/h3-small-1015/Stage/Five510OldEarly1015.olean",
    "/workspace/scratch/2ad3bf610b58/h3-small-1015/Stage/Five510OldLate1015.olean",
    "/workspace/scratch/2ad3bf610b58/h3-small-1015/Stage/P27FromP37Five5101015.olean",
    "/workspace/scratch/2ad3bf610b58/h3-root-0853/Five812Fresh/FreshFinal/objects/PureNumericRoster1858.olean",
    "/workspace/scratch/2ad3bf610b58/h3-root-0853/Five812Fresh/FreshFinal/objects/EvenPureQuotaPhysical1858.olean"]
  let objs ← paths.mapM fun p => do
    let (d, _) ← liftIO <| Lean.readModuleData ⟨p⟩
    pure (p,d.constants)
  for n in [`RectangularH3.Backwards107.five_5_10_old_late1015,
            `RectangularH3.Backwards107.five_5_10_p27_from_p37_1015] do
    fiveReplayProof1059 objs n
namespace RectangularH3.Backwards107
theorem five_5_10_p30_actual1059 :
  Strict 5 5 10 ∧ expected 5 5 10=14 ∧
    10=smallRankHigh0225 5 5 14 ∧ scopeAfterGroupedShift0411 5 5 10 ∧
      Cap scopeAfterGroupedShift0411 5 5 10 := by
  obtain ⟨hs,hp,hcap⟩ := (five_5_10_p27_from_p37_1015 five_5_10_old_late1015)
  have hG := five_5_10_no_grouped1015
  have hA : ¬activePermutationHit0338 5 5 10 := fun h=>hG (active_hit_implies_grouped_0534 h)
  have hCy : ¬cyclicShiftNativeHit0338 5 5 10 := fun h=>hA (cyclic_hit_implies_active_hit0338 hs h)
  have hp28 : scopeAfterCyclicShift0338 5 5 10 := ⟨hp,hcap,hCy⟩
  have hc28 : Cap scopeAfterCyclicShift0338 5 5 10 := fun hu hn=>hcap hu hn.1
  have hp29 : scopeAfterActiveShift0338 5 5 10 := ⟨hp28,hc28,hA⟩
  have hc29 : Cap scopeAfterActiveShift0338 5 5 10 := fun hu hn=>hc28 hu hn.1
  exact ⟨hs,by decide +kernel,by decide +kernel,⟨hp29,hc29,hG⟩,fun hu hn=>hc29 hu hn.1⟩

theorem five_5_10_p40_direct1059 :
 Strict 5 5 10 ∧ expected 5 5 10=14 ∧
 10=smallRankHigh0225 5 5 14 ∧ scopeAfterFourFirstExcess0933 5 5 10 ∧
 Cap scopeAfterFourFirstExcess0933 5 5 10 := by
 obtain ⟨hs,hr,ht,hp30,hc30⟩ := five_5_10_p30_actual1059
 have hn31 : ¬fiveBottomOddHit0411 5 5 10 := by rintro ⟨m,_,_,hb,hc⟩; omega
 have hp31 : scopeAfterOddFiveBottom0411 5 5 10 := ⟨hp30,hc30,hn31⟩
 have hc31 : Cap scopeAfterOddFiveBottom0411 5 5 10 := fun u hn=>hc30 u hn.1
 have hn32 : ¬fiveBottomEvenHit0411 5 5 10 := by rintro ⟨m,_,_,hb,hc⟩; omega
 have hp32 : scopeAfterEvenFiveBottom0450 5 5 10 := ⟨hp31,hc31,hn32⟩
 have hc32 : Cap scopeAfterEvenFiveBottom0450 5 5 10 := fun u hn=>hc31 u hn.1
 have hn33 : ¬fiveGapTwoOddHit0534 5 5 10 := by rintro ⟨m,_,_,hb,hc⟩; omega
 have hp33 : scopeAfterGapTwoOdd0534 5 5 10 := ⟨hp32,hc32,hn33⟩
 have hc33 : Cap scopeAfterGapTwoOdd0534 5 5 10 := fun u hn=>hc32 u hn.1
 have hn34 : ¬thirdG9FullRankTopHit0615 5 5 10 := by rintro ⟨_,_,t,h6,ha,_,_⟩; omega
 have hp34 : scopeAfterG9FullRankTop0615 5 5 10 := ⟨hp33,hc33,hn34⟩
 have hc34 : Cap scopeAfterG9FullRankTop0615 5 5 10 := fun u hn=>hc33 u hn.1
 have hn35 : ¬fiveGapTwoEvenHit0615 5 5 10 := by rintro ⟨m,_,_,hb,hc⟩; omega
 have hp35 : scopeAfterGapTwoEven0615 5 5 10 := ⟨hp34,hc34,hn35⟩
 have hc35 : Cap scopeAfterGapTwoEven0615 5 5 10 := fun u hn=>hc34 u hn.1
 have hn36 : ¬seven7717Hit0711 5 5 10 := by unfold seven7717Hit0711; omega
 have hp36 : scopeAfterSeven77170711 5 5 10 := ⟨hp35,hc35,hn36⟩
 have hc36 : Cap scopeAfterSeven77170711 5 5 10 := fun u hn=>hc35 u hn.1
 have hn37 : ¬five1014Hit0812 5 5 10 := by unfold five1014Hit0812; omega
 have hp37 : scopeAfterFive10140812 5 5 10 := ⟨hp36,hc36,hn37⟩
 have hc37 : Cap scopeAfterFive10140812 5 5 10 := fun u hn=>hc36 u hn.1
 have hn38 : ¬five1216Hit0853 5 5 10 := by unfold five1216Hit0853; omega
 have hp38 : scopeAfterFive12160853 5 5 10 := ⟨hp37,hc37,hn38⟩
 have hc38 : Cap scopeAfterFive12160853 5 5 10 := fun u hn=>hc37 u hn.1
 have hn39 : ¬five812Hit0853 5 5 10 := by unfold five812Hit0853; omega
 have hp39 : scopeAfterFive8120853 5 5 10 := ⟨hp38,hc38,hn39⟩
 have hc39 : Cap scopeAfterFive8120853 5 5 10 := fun u hn=>hc38 u hn.1
 have hn40 : ¬fourFirstExcessHit0933 5 5 10 := by unfold fourFirstExcessHit0933; simp
 have hp40 : scopeAfterFourFirstExcess0933 5 5 10 := ⟨hp39,hc39,hn40⟩
 have hc40 : Cap scopeAfterFourFirstExcess0933 5 5 10 := fun u hn=>hc39 u hn.1
 exact ⟨hs,hr,ht,hp40,hc40⟩
theorem five_5_10_p45_actual1059 :
    Strict 5 5 10 ∧ expected 5 5 10=14 ∧
    10=smallRankHigh0225 5 5 14 ∧ scopeAfterFirstDeficitAll1059 5 5 10 ∧
    Cap scopeAfterFirstDeficitAll1059 5 5 10 := by
  obtain ⟨hs,hr,ht,hp,hcap⟩:=five_5_10_p40_direct1059
  have hn41 : ¬fiveFirstExcessHit1015 5 5 10 := by unfold fiveFirstExcessHit1015;decide +kernel
  have h41 : scopeAfterFiveFirstExcess1015 5 5 10 := ⟨hp,hcap,hn41⟩
  have hc41 : Cap scopeAfterFiveFirstExcess1015 5 5 10:=fun u hn=>hcap u hn.1
  have hn42 : ¬fourFirstExcessShortHit1015 5 5 10 := by unfold fourFirstExcessShortHit1015;decide +kernel
  have h42 : scopeAfterFourFirstExcessShort1015 5 5 10 := ⟨h41,hc41,hn42⟩
  have hc42 : Cap scopeAfterFourFirstExcessShort1015 5 5 10:=fun u hn=>hc41 u hn.1
  have hn43 : ¬generalFirstExcessHit1015 5 5 10 := by unfold generalFirstExcessHit1015;decide +kernel
  have h43 : scopeAfterGeneralFirstExcess1015 5 5 10 := ⟨h42,hc42,hn43⟩
  have hc43 : Cap scopeAfterGeneralFirstExcess1015 5 5 10:=fun u hn=>hc42 u hn.1
  have hn44 : ¬generalFirstExcessShortHit1015 5 5 10 := by unfold generalFirstExcessShortHit1015;decide +kernel
  have h44 : scopeAfterGeneralFirstExcessShort1015 5 5 10 := ⟨h43,hc43,hn44⟩
  have hc44 : Cap scopeAfterGeneralFirstExcessShort1015 5 5 10:=fun u hn=>hc43 u hn.1
  have hn45 : ¬generalFirstExcessAllHit1059 5 5 10 := by unfold generalFirstExcessAllHit1059;decide +kernel
  exact ⟨hs,hr,ht,⟨h44,hc44,hn45⟩,fun u hn=>hc44 u hn.1⟩

#print axioms five_5_10_p30_actual1059
#print axioms five_5_10_p40_direct1059
#print axioms five_5_10_p45_actual1059
end RectangularH3.Backwards107
