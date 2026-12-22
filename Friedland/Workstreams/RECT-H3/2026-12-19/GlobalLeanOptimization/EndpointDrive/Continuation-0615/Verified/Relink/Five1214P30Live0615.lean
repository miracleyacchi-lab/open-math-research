import Five1214P27Live0615
import PairBudget0411
import GroupedShiftCutP290411
import SmallDeficitCanonical0225

namespace RectangularH3.Backwards107
theorem five_12_14_p30_live0615 :
    Strict 5 12 14 ∧ expected 5 12 14=29 ∧ 14=smallRankHigh0225 5 12 29 ∧
      scopeAfterGroupedShift0411 5 12 14 ∧ Cap scopeAfterGroupedShift0411 5 12 14 := by
  obtain ⟨hs,hp,hcap⟩ := five_12_14_p27_live0615
  have hh : 2*expected 5 12 14 < 5*12 := by decide +kernel
  have hp28 : scopeAfterCyclicShift0338 5 12 14 :=
    ⟨hp,hcap,cyclic_under_half_not_hit0411 hh⟩
  have hc28 : Cap scopeAfterCyclicShift0338 5 12 14 := fun hu hn=>hcap hu hn.1
  have hp29 : scopeAfterActiveShift0338 5 12 14 :=
    ⟨hp28,hc28,active_under_half_not_hit0411 hh⟩
  have hc29 : Cap scopeAfterActiveShift0338 5 12 14 := fun hu hn=>hc28 hu hn.1
  exact ⟨hs,by decide +kernel,by decide +kernel,⟨hp29,hc29,grouped_under_half_not_hit0411 hh⟩,
    fun hu hn=>hc29 hu hn.1⟩
#print axioms five_12_14_p30_live0615
end RectangularH3.Backwards107
