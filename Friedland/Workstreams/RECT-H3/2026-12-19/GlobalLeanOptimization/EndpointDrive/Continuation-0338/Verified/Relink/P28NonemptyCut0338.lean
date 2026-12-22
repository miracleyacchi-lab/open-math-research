import FirstAxis78292P27Live0338
import SevenFiveCyclicWitness0338
import CyclicShiftCutP270338
import SmallDeficitCanonical0225

namespace RectangularH3.Backwards107

theorem p28_cyclic_new_rank_top_example0338 :
    Strict 7 82 92 ∧ expected 7 82 92=296 ∧
    92=smallRankHigh0225 7 82 296 ∧
    scopeAfterNoncyclic79140258 7 82 92 ∧ Cap scopeAfterNoncyclic79140258 7 82 92 ∧
    cyclicShiftNativeHit0338 7 82 92 ∧ ¬scopeAfterCyclicShift0338 7 82 92 := by
  obtain ⟨hs,hp,hcap⟩ := first_axis_seven_82_92_p27_live0338
  have h : cyclicShiftNativeHit0338 7 82 92 := by
    exact seven_five_cyclic_hit0338 (m:=41) (by decide)
  exact ⟨hs,by decide +kernel,by decide +kernel,hp,hcap,h,fun hc=>hc.2.2 h⟩

#print axioms p28_cyclic_new_rank_top_example0338
end RectangularH3.Backwards107
