import SecondTailFactorCore145
import SecondTailProduct145
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.Second.TailFlat145
open Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- The two stored factors suffice for the genuine geometric last owner
when they are matched to the typed radial basis and last slice basis.
The factor matches are the only numerical hypotheses left here. -/
theorem last_flat_kernel_of_factors (W : FlatW) (H : SliceH)
    (hW : (tailLeft * W.submatrix pairRow181.symm id) = TailNumeric145.PF)
    (hH : H lastK = TailNumeric145.HF) :
    ∀ v, (ownerLastFlat181 W H).mulVec v = 0 → v = 0 := by
  have eq : packedView last181Packed =
      (ownerLastFlat181 W H).submatrix select (Equiv.refl (Fin 11)) := by
    change packedView last181Packed = (ownerLastFlat181 W H).submatrix select id
    rw [tailFactor, hW, hH, TailNumeric145.product_is_literal]
  exact lift_checked_minor_kernel144 (ownerLastFlat181 W H) select (Equiv.refl _)
    (packedView last181Packed) eq last181_literal_minor_kernel_zero

#print axioms last_flat_kernel_of_factors
end RectangularH3.Second.TailFlat145
