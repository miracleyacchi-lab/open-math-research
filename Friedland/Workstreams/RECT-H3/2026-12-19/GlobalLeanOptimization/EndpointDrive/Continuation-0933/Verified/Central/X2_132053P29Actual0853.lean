import ActiveShiftCutP280338
import ActiveCyclicInclusion0338
import X2_132053P27Actual0853
import X2_132053NoActive0853
namespace RectangularH3.Backwards107

theorem x2_132053_actual_p29_live0853 :
    Strict 13 20 53 ∧ scopeAfterActiveShift0338 13 20 53 ∧
      Cap scopeAfterActiveShift0338 13 20 53 := by
  obtain ⟨hs,hp,hcap⟩ := x2_132053_actual_p27_live0853
  have hA := x2_132053_no_active_permutation0853
  have hCy : ¬cyclicShiftNativeHit0338 13 20 53 := fun h=>hA (cyclic_hit_implies_active_hit0338 hs h)
  have hp28 : scopeAfterCyclicShift0338 13 20 53 := ⟨hp,hcap,hCy⟩
  have hc28 : Cap scopeAfterCyclicShift0338 13 20 53 := fun hu hn=>hcap hu hn.1
  exact ⟨hs,⟨hp28,hc28,hA⟩,fun hu hn=>hc28 hu hn.1⟩

#print axioms x2_132053_actual_p29_live0853
end RectangularH3.Backwards107
