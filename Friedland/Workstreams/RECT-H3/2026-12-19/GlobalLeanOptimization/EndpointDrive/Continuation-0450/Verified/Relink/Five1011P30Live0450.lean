import Five1011P27Live0450
import PairBudget0411
import GroupedShiftCutP290411
import SmallDeficitCanonical0225

namespace RectangularH3.Backwards107
theorem five_10_11_p30_live0450 :
    Strict 5 10 11 ∧ expected 5 10 11=23 ∧ 11=smallRankHigh0225 5 10 23 ∧
      scopeAfterGroupedShift0411 5 10 11 ∧ Cap scopeAfterGroupedShift0411 5 10 11 := by
  obtain ⟨hs,hp,hcap⟩ := five_10_11_p27_live0450
  have hh : 2*expected 5 10 11 < 5*10 := by decide +kernel
  have hp28 : scopeAfterCyclicShift0338 5 10 11 :=
    ⟨hp,hcap,cyclic_under_half_not_hit0411 hh⟩
  have hc28 : Cap scopeAfterCyclicShift0338 5 10 11 := fun hu hn=>hcap hu hn.1
  have hp29 : scopeAfterActiveShift0338 5 10 11 :=
    ⟨hp28,hc28,active_under_half_not_hit0411 hh⟩
  have hc29 : Cap scopeAfterActiveShift0338 5 10 11 := fun hu hn=>hc28 hu hn.1
  exact ⟨hs,by decide +kernel,by decide +kernel,⟨hp29,hc29,grouped_under_half_not_hit0411 hh⟩,
    fun hu hn=>hc29 hu hn.1⟩
#print axioms five_10_11_p30_live0450
end RectangularH3.Backwards107
