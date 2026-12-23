import GroupedShiftCutP290411
import P27Five1216Actual0853
import Five1216NoGroupedCompact0853
import ActiveIntoGrouped0534
import ActiveCyclicInclusion0338
import SmallDeficitCanonical0225
namespace RectangularH3.Backwards107
theorem five_12_16_p30_actual0853 :
  Strict 5 12 16 ∧ expected 5 12 16=31 ∧
    16=smallRankHigh0225 5 12 31 ∧ scopeAfterGroupedShift0411 5 12 16 ∧
      Cap scopeAfterGroupedShift0411 5 12 16 := by
  obtain ⟨hs,hp,hcap⟩ := five_12_16_p27_actual0853
  have hG := five_12_16_no_grouped_compact0853
  have hA : ¬activePermutationHit0338 5 12 16 := fun h=>hG (active_hit_implies_grouped_0534 h)
  have hCy : ¬cyclicShiftNativeHit0338 5 12 16 := fun h=>hA (cyclic_hit_implies_active_hit0338 hs h)
  have hp28 : scopeAfterCyclicShift0338 5 12 16 := ⟨hp,hcap,hCy⟩
  have hc28 : Cap scopeAfterCyclicShift0338 5 12 16 := fun hu hn=>hcap hu hn.1
  have hp29 : scopeAfterActiveShift0338 5 12 16 := ⟨hp28,hc28,hA⟩
  have hc29 : Cap scopeAfterActiveShift0338 5 12 16 := fun hu hn=>hc28 hu hn.1
  exact ⟨hs,by decide +kernel,by decide +kernel,⟨hp29,hc29,hG⟩,fun hu hn=>hc29 hu hn.1⟩
#print axioms five_12_16_p30_actual0853
end RectangularH3.Backwards107
