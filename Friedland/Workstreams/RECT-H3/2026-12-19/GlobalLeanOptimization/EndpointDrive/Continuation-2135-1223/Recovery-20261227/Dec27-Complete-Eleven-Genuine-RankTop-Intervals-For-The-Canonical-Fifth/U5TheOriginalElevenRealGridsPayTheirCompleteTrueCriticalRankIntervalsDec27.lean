import ActualElevenLastOriginalU5FullPhysicalGridsDec27
import IndependentLeafPortsForActual199Dec25
namespace RectangularH3.Backwards107.YearEnd
open RectangularH3.V24Strict.OriginalSelectedPhysicalElevenDec27
/-- Preserve the original critical rank and use the already proven genuine rank-step for every lower height. -/
def originalElevenRealRankTopFormatScopeDec27 : Scope := fun a b c =>
 (a,b,smallRankHigh0225 a b (expected a b c),expected a b c)∈lastRows35
theorem all_original_eleven_marked_top_points_supply_the_complete_critical_rank_interval_dec27 :
 Valid originalElevenRealRankTopFormatScopeDec27 := by
 intro a b c s p
 obtain ⟨hr,he⟩:=strict_rank_range0143 s
 apply grid_from_rank_top_under_cuts0225 rank_step_recovery_full0225 s hr he rfl
 intro _ _
 exact lastPaid35 _ p
theorem fifth_only_outside_the_original_eleven_unconditional_rank_intervals_is_exact_dec27 (P:Scope):
 RootPortFifth198 P ↔ RootPortFifth198 (fun a b c=>P a b c ∧ ¬originalElevenRealRankTopFormatScopeDec27 a b c) := by
 constructor
 · intro h a b c s p lo hi ha ua hb miss hard
   exact h s ⟨p.1.1,p.2⟩ lo hi ha ua hb miss hard
 intro h a b c s p lo hi ha ua hb miss hard
 by_cases paid:originalElevenRealRankTopFormatScopeDec27 a b c
 · exact all_original_eleven_marked_top_points_supply_the_complete_critical_rank_interval_dec27 s paid
 exact h s ⟨⟨p.1,paid⟩,p.2⟩ lo hi ha ua hb miss hard
#print axioms all_original_eleven_marked_top_points_supply_the_complete_critical_rank_interval_dec27
#print axioms fifth_only_outside_the_original_eleven_unconditional_rank_intervals_is_exact_dec27
end RectangularH3.Backwards107.YearEnd
