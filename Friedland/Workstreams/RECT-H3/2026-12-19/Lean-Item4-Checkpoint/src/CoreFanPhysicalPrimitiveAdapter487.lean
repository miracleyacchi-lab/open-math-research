import CoreFanPhysicalFiniteAmbient486
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
namespace RectangularH3.FortyEight.SmallWide
open Polynomial
noncomputable section
/-- Translate a primitive element expressed in the field-adjoin API into
the precise polynomial-evaluation surjectivity required by the derivation tower. -/
theorem physical_primitive_aeval487 {K L : Type*}
    [Field K] [Field L] [Algebra K L]
    (z : L) (hz : IsIntegral K z)
    (htop : IntermediateField.adjoin K ({z} : Set L) = ⊤) :
    Function.Surjective (Polynomial.aeval z : Polynomial K →ₐ[K] L) := by
  have hr : Algebra.adjoin K ({z} : Set L) = ⊤ :=
    (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun x hx => (Set.mem_singleton_iff.mp hx).symm ▸ hz.isAlgebraic)).mp htop
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top] at hr
  exact hr
#print axioms physical_primitive_aeval487
end
end RectangularH3.FortyEight.SmallWide
