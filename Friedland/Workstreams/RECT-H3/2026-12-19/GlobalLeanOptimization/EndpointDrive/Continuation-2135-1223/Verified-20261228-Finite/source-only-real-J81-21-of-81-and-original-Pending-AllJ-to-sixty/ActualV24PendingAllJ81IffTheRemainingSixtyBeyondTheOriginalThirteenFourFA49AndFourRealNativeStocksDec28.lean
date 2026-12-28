import JDirect
import FAFixed49
import TheSameZeroBillPhysicalConstructionPaysEveryAdmissibleEqualStockAndTwoPreviouslyUnlistedOriginalJ81Endpoints225And318Dec28
import TwoGenuineJ81OrdinaryRankEndpoints222And302HaveTheRealOriginalTwoBillPhysicalReceiverTablesAndCriticalGridsDec28
namespace FACombo.NewActualJ81BookDec28
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
/-- The four physical original FA49 positives in J81, plus four true native bill tables independent of the old direct13 book. FA230 is not a member of J81. -/
def extra8 : List Quad := [(15,15,33,122),(14,19,36,143),(19,21,43,212),(22,23,48,267),
  (20,21,45,225),(24,25,53,318),(20,20,47,222),(23,24,54,302)]
def live60 : List Quad := leftJ.filter fun q => q ∉ extra8
theorem v24_copied_J81_and_original_native_J81_have_the_same_quadruples :
    ∀ z : Quad, z ∈ Pending.J81OriginalRankRosterDec25 ↔ z ∈ RectangularH3.Backwards107.J81OriginalRankRosterDec25 := by
  have fwd : Pending.J81OriginalRankRosterDec25.all (fun z => decide (z ∈ RectangularH3.Backwards107.J81OriginalRankRosterDec25)) = true := by decide +kernel
  have rev : RectangularH3.Backwards107.J81OriginalRankRosterDec25.all (fun z => decide (z ∈ Pending.J81OriginalRankRosterDec25)) = true := by decide +kernel
  intro z
  exact ⟨fun h => of_decide_eq_true (List.all_eq_true.mp fwd _ h), fun h => of_decide_eq_true (List.all_eq_true.mp rev _ h)⟩
theorem all_eight_current_v24_roster_additions_pay_the_original_J_grids : On extra8 := by
  intro q h
  simp only [extra8,List.mem_cons,List.not_mem_nil,or_false] at h
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl := h
  · exact Reduced40.gridFA49_15_15_33_122
  · exact Reduced40.gridFA49_14_19_36_143
  · exact Reduced40.gridFA49_19_21_43_212
  · exact Reduced40.gridFA49_22_23_48_267
  · exact ExactEqualStockHitDec28.new_j81_points_225_and_318_have_original_critical_grids_and_were_already_inside_the_true_finite_roster.1.1
  · exact ExactEqualStockHitDec28.new_j81_points_225_and_318_have_original_critical_grids_and_were_already_inside_the_true_finite_roster.2.1
  · exact TwoActualOrdinaryJ81PaymentsDec28.the_two_actual_original_J81_critical_grids_and_current_roster_memberships_from_the_real_native_integer_table.1.2.1
  · exact TwoActualOrdinaryJ81PaymentsDec28.the_two_actual_original_J81_critical_grids_and_current_roster_memberships_from_the_real_native_integer_table.2.2.1
theorem exact_native_21_of_81_ledger_and_sixty_distinct_still_wanted_here :
    (checkedJ++extra8).length=21 ∧ (checkedJ++extra8).Nodup ∧ extra8.all (fun z=>decide (z∈leftJ)) = true ∧
    live60.length=60 ∧ live60.Nodup := by decide +kernel
theorem actual_paper_pending_J81_iff_the_remaining_60_with_every_other_problem_untouched : Pending.AllJ ↔ On live60 := by
  refine allJ_iff.trans ?_
  constructor
  · intro h z hz
    exact h z (List.mem_filter.mp hz).1
  intro h z hz
  by_cases paid : z∈extra8
  · exact all_eight_current_v24_roster_additions_pay_the_original_J_grids z paid
  exact h z (List.mem_filter.mpr ⟨hz,by simpa using paid⟩)
end FACombo.NewActualJ81BookDec28
