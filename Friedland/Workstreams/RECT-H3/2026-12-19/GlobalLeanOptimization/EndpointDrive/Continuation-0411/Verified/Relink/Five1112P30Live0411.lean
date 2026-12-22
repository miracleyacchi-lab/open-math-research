import Five1112P27Live0411
import PairBudget0411
import GroupedShiftCutP290411
import SmallDeficitCanonical0225

namespace RectangularH3.Backwards107
theorem five_11_12_p30_live0411 :
    Strict 5 11 12 ∧ expected 5 11 12=26 ∧ 12=smallRankHigh0225 5 11 26 ∧
      scopeAfterGroupedShift0411 5 11 12 ∧ Cap scopeAfterGroupedShift0411 5 11 12 := by
  obtain ⟨hs,hp,hcap⟩ := five_11_12_p27_live0411
  have hh : 2*expected 5 11 12 < 5*11 := by decide +kernel
  have hp28 : scopeAfterCyclicShift0338 5 11 12 :=
    ⟨hp,hcap,cyclic_under_half_not_hit0411 hh⟩
  have hc28 : Cap scopeAfterCyclicShift0338 5 11 12 := fun hu hn=>hcap hu hn.1
  have hp29 : scopeAfterActiveShift0338 5 11 12 :=
    ⟨hp28,hc28,active_under_half_not_hit0411 hh⟩
  have hc29 : Cap scopeAfterActiveShift0338 5 11 12 := fun hu hn=>hc28 hu hn.1
  exact ⟨hs,by decide +kernel,by decide +kernel,⟨hp29,hc29,grouped_under_half_not_hit0411 hh⟩,
    fun hu hn=>hc29 hu hn.1⟩
#print axioms five_11_12_p30_live0411
end RectangularH3.Backwards107
