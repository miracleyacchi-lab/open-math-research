import GroupedShiftCutP290411
import P27Five812Actual0853
import Five812NoGroupedCompact0853
import ActiveIntoGrouped0534
import ActiveCyclicInclusion0338
import SmallDeficitCanonical0225
namespace RectangularH3.Backwards107
theorem five_8_12_p30_actual0853 :
  Strict 5 8 12 ∧ expected 5 8 12=21 ∧
    12=smallRankHigh0225 5 8 21 ∧ scopeAfterGroupedShift0411 5 8 12 ∧
      Cap scopeAfterGroupedShift0411 5 8 12 := by
  obtain ⟨hs,hp,hcap⟩ := five_8_12_p27_actual0853
  have hG := five_8_12_no_grouped_compact0853
  have hA : ¬activePermutationHit0338 5 8 12 := fun h=>hG (active_hit_implies_grouped_0534 h)
  have hCy : ¬cyclicShiftNativeHit0338 5 8 12 := fun h=>hA (cyclic_hit_implies_active_hit0338 hs h)
  have hp28 : scopeAfterCyclicShift0338 5 8 12 := ⟨hp,hcap,hCy⟩
  have hc28 : Cap scopeAfterCyclicShift0338 5 8 12 := fun hu hn=>hcap hu hn.1
  have hp29 : scopeAfterActiveShift0338 5 8 12 := ⟨hp28,hc28,hA⟩
  have hc29 : Cap scopeAfterActiveShift0338 5 8 12 := fun hu hn=>hc28 hu hn.1
  exact ⟨hs,by decide +kernel,by decide +kernel,⟨hp29,hc29,hG⟩,fun hu hn=>hc29 hu hn.1⟩
#print axioms five_8_12_p30_actual0853
end RectangularH3.Backwards107
