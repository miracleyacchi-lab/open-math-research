import GroupedShiftCutP290411
import P27Five1760Actual1015
import Five1760NoGroupedCompact1015
import ActiveIntoGrouped0534
import ActiveCyclicInclusion0338
import SmallDeficitCanonical0225
namespace RectangularH3.Backwards107
theorem five_17_60_p30_actual1015 :
  Strict 5 17 60 ∧ expected 5 17 60=64 ∧
    60=smallRankHigh0225 5 17 64 ∧ scopeAfterGroupedShift0411 5 17 60 ∧
      Cap scopeAfterGroupedShift0411 5 17 60 := by
  obtain ⟨hs,hp,hcap⟩ := five_17_60_p27_actual1015
  have hG := five_17_60_no_grouped1015
  have hA : ¬activePermutationHit0338 5 17 60 := fun h=>hG (active_hit_implies_grouped_0534 h)
  have hCy : ¬cyclicShiftNativeHit0338 5 17 60 := fun h=>hA (cyclic_hit_implies_active_hit0338 hs h)
  have hp28 : scopeAfterCyclicShift0338 5 17 60 := ⟨hp,hcap,hCy⟩
  have hc28 : Cap scopeAfterCyclicShift0338 5 17 60 := fun hu hn=>hcap hu hn.1
  have hp29 : scopeAfterActiveShift0338 5 17 60 := ⟨hp28,hc28,hA⟩
  have hc29 : Cap scopeAfterActiveShift0338 5 17 60 := fun hu hn=>hc28 hu hn.1
  exact ⟨hs,by decide +kernel,by decide +kernel,⟨hp29,hc29,hG⟩,fun hu hn=>hc29 hu hn.1⟩
#print axioms five_17_60_p30_actual1015
end RectangularH3.Backwards107
