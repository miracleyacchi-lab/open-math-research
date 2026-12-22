import Five1315P27Live0534
import PairBudget0411
import GroupedShiftCutP290411
import SmallDeficitCanonical0225

namespace RectangularH3.Backwards107
theorem five_13_15_p30_live0534 :
    Strict 5 13 15 ∧ expected 5 13 15=32 ∧ 15=smallRankHigh0225 5 13 32 ∧
      scopeAfterGroupedShift0411 5 13 15 ∧ Cap scopeAfterGroupedShift0411 5 13 15 := by
  obtain ⟨hs,hp,hcap⟩ := five_13_15_p27_live0534
  have hh : 2*expected 5 13 15 < 5*13 := by decide +kernel
  have hp28 : scopeAfterCyclicShift0338 5 13 15 :=
    ⟨hp,hcap,cyclic_under_half_not_hit0411 hh⟩
  have hc28 : Cap scopeAfterCyclicShift0338 5 13 15 := fun hu hn=>hcap hu hn.1
  have hp29 : scopeAfterActiveShift0338 5 13 15 :=
    ⟨hp28,hc28,active_under_half_not_hit0411 hh⟩
  have hc29 : Cap scopeAfterActiveShift0338 5 13 15 := fun hu hn=>hc28 hu hn.1
  exact ⟨hs,by decide +kernel,by decide +kernel,⟨hp29,hc29,grouped_under_half_not_hit0411 hh⟩,
    fun hu hn=>hc29 hu hn.1⟩
#print axioms five_13_15_p30_live0534
end RectangularH3.Backwards107
