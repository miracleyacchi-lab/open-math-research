import GroupedShiftCutP290411
import P27Five1014Actual0812
import Five1014NoGroupedCompact0812
import ActiveIntoGrouped0534
import ActiveCyclicInclusion0338
import SmallDeficitCanonical0225
namespace RectangularH3.Backwards107
theorem five_10_14_p30_actual0812 :
  Strict 5 10 14 ∧ expected 5 10 14=26 ∧
    14=smallRankHigh0225 5 10 26 ∧ scopeAfterGroupedShift0411 5 10 14 ∧
      Cap scopeAfterGroupedShift0411 5 10 14 := by
  obtain ⟨hs,hp,hcap⟩ := five_10_14_p27_actual0812
  have hG := five_10_14_no_grouped_compact0812
  have hA : ¬activePermutationHit0338 5 10 14 := fun h=>hG (active_hit_implies_grouped_0534 h)
  have hCy : ¬cyclicShiftNativeHit0338 5 10 14 := fun h=>hA (cyclic_hit_implies_active_hit0338 hs h)
  have hp28 : scopeAfterCyclicShift0338 5 10 14 := ⟨hp,hcap,hCy⟩
  have hc28 : Cap scopeAfterCyclicShift0338 5 10 14 := fun hu hn=>hcap hu hn.1
  have hp29 : scopeAfterActiveShift0338 5 10 14 := ⟨hp28,hc28,hA⟩
  have hc29 : Cap scopeAfterActiveShift0338 5 10 14 := fun hu hn=>hc28 hu hn.1
  exact ⟨hs,by decide +kernel,by decide +kernel,⟨hp29,hc29,hG⟩,fun hu hn=>hc29 hu hn.1⟩
#print axioms five_10_14_p30_actual0812
end RectangularH3.Backwards107
