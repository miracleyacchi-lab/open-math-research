import ActualScalar661HighSmallBoxThirdNineSharp51AndLiveFA22ExactSplitDec26
open RectangularH3 RectangularH3.Backwards107
namespace RectangularH3.Backwards107.YearEnd.TwoActualOrdinaryJ81PaymentsDec28
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
private def into13 (j:ℕ) : Fin 13 := ⟨j%13,Nat.mod_lt _ (by decide)⟩
private def left222 (h:Fin 34) : Fin 13 := into13 (if h.val<26 then h.val%13 else if h.val<31 then 2*(h.val-26) else h.val-21)
private def right222 (h:Fin 34) : Fin 13 := into13 (if h.val<26 then h.val%13 else if h.val<31 then 2*(h.val-26)+1 else h.val-21)
private def pay222 (h:Fin 34) : Fin 7 := if 26≤h.val ∧ h.val<31 then 3 else 0
theorem original_j81_rank_222_has_thirty_four_real_donors_paying_all_thirteen_true_light_receivers :
    ActualArbitraryTwoBillsNativeIntegerTableAtTrueHeightDec26 20 20 47 := by
  refine ⟨34,13,4,4,4,6,left222,right222,pay222,?_⟩
  decide +kernel
private def into22 (j:ℕ) : Fin 22 := ⟨j%22,Nat.mod_lt _ (by decide)⟩
private def left302 (h:Fin 32) : Fin 22 := into22 (if h.val<20 then h.val else if h.val<24 then 20+(h.val-20)/2 else 4+2*(h.val-24))
private def right302 (h:Fin 32) : Fin 22 := into22 (if h.val<20 then h.val else if h.val<24 then h.val-20 else 5+2*(h.val-24))
private def pay302 (h:Fin 32) : Fin 11 := if h.val<20 then 0 else if h.val<24 then 7 else 5
theorem original_j81_rank_302_has_thirty_two_real_donors_paying_all_twenty_two_true_light_receivers :
    ActualArbitraryTwoBillsNativeIntegerTableAtTrueHeightDec26 23 24 54 := by
  refine ⟨32,22,5,5,5,10,left302,right302,pay302,?_⟩
  decide +kernel
private theorem current {a b c:ℕ}(q:ActualArbitraryTwoBillsNativeIntegerTableAtTrueHeightDec26 a b c) :
    ActualLiteral679FA47TrueNineUpperAndFourShortFiveAllSixDec26 a b c := by
  have old : ActualCanonicalSharp118bFullLow9To30AllSevenFourAndTenThreeAllAxesDec26 a b c :=
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl q)))))
  exact Or.inl (Or.inl (Or.inl old))
theorem the_two_actual_original_J81_critical_grids_and_current_roster_memberships_from_the_real_native_integer_table :
    ((20,20,47,222) ∈ J81OriginalRankRosterDec25 ∧ GridSpan 20 20 47 222 ∧ ActualLiteral679FA47TrueNineUpperAndFourShortFiveAllSixDec26 20 20 47) ∧
    ((23,24,54,302) ∈ J81OriginalRankRosterDec25 ∧ GridSpan 23 24 54 302 ∧ ActualLiteral679FA47TrueNineUpperAndFourShortFiveAllSixDec26 23 24 54) := by
  have p := original_j81_rank_222_has_thirty_four_real_donors_paying_all_thirteen_true_light_receivers
  have q := original_j81_rank_302_has_thirty_two_real_donors_paying_all_twenty_two_true_light_receivers
  exact ⟨⟨by decide +kernel,the_whole_pure_native_integer_table_with_arbitrary_receivers_and_unequal_two_way_bills_has_real_grid p,current p⟩,
    ⟨by decide +kernel,the_whole_pure_native_integer_table_with_arbitrary_receivers_and_unequal_two_way_bills_has_real_grid q,current q⟩⟩
end RectangularH3.Backwards107.YearEnd.TwoActualOrdinaryJ81PaymentsDec28
