import CoreFanPhysicalSimpleDeriv458
import CoreFanPhysicalCoeffDeriv459

namespace RectangularH3.FortyEight.SmallWide
open Polynomial
noncomputable section

/-- Extend a target-valued derivation through a simple algebraic
extension in characteristic zero, using the cached polynomial APIs. -/
theorem physical_deriv_simple_lift461 {C K L : Type*}
    [Field C] [Field K] [Field L] [CharZero K]
    [Algebra C K] [Algebra C L] [Algebra K L] [IsScalarTower C K L]
    (z : L) (hz : IsIntegral K z)
    (hs : Function.Surjective (aeval z : K[X] →ₐ[K] L))
    (d : Derivation C K L) :
    ∃ e : Derivation C L L, ∀ a : K, e (algebraMap K L a)=d a := by
  have h1 : physicalCoeffDeriv459 d.toLinearMap z 1 = 0 := by
    rw [← Polynomial.monomial_zero_one,physical_coeff_deriv_monomial459]
    simp
  have hMul := physical_coeff_deriv_leibniz459 d.toLinearMap z (fun a b => by
    change d (a*b) = (algebraMap K L) a*d b+(algebraMap K L) b*d a
    simpa only [Algebra.smul_def] using d.leibniz a b)
  obtain ⟨e,he⟩ := physical_simple_deriv_extension458 z hz hs
    (physicalCoeffDeriv459 d.toLinearMap z) h1 hMul
  refine ⟨e,fun a => ?_⟩
  simpa [← Polynomial.monomial_zero_left,physical_coeff_deriv_monomial459] using he a

#print axioms physical_deriv_simple_lift461
end
end RectangularH3.FortyEight.SmallWide
