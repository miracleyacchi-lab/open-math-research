import CoreFanWeightedFlagMatrix382
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap
open scoped Matrix

/-- The same flag kernel also recovers the actual contact rows needed
in the base-point moving-radial argument. -/
theorem fan_weighted_flag_row_space387 {K L P : Type*}
    [Field K] [Fintype L] [Fintype P] [DecidableEq P]
    (B : Matrix L P K) (S : Submodule K (P → K))
    (h : ∀ g, B *ᵥ g=0 ↔ dotProductEquiv K P g∈S.dualAnnihilator) :
    range B.transpose.mulVecLin = S := by
  have he : (range B.transpose.mulVecLin).dualAnnihilator=S.dualAnnihilator := by
    ext z
    obtain ⟨g,rfl⟩ := (dotProductEquiv K P).surjective z
    simpa only [Matrix.transpose_transpose] using
      (fan_weighted_dual_ker_transpose382 B.transpose g).symm.trans (h g)
  have hc := congrArg Submodule.dualCoannihilator he
  simpa only [Subspace.dualAnnihilator_dualCoannihilator_eq] using hc

#print axioms fan_weighted_flag_row_space387
end RectangularH3.FortyEight.SmallWide
