import CoreFanPhysicalDerivDescend457
import Mathlib.Algebra.Polynomial.Basic

namespace RectangularH3.FortyEight.SmallWide
open Polynomial
noncomputable section

variable {C K L : Type*} [Field C] [Field K] [Field L]
  [Algebra C K] [Algebra C L] [Algebra K L] [IsScalarTower C K L]

private def monomialBasis459 (K : Type*) [Field K] : Module.Basis ℕ K K[X] :=
  .ofRepr ((Polynomial.toFinsuppIsoLinear K).trans (AddMonoidAlgebra.coeffLinearEquiv _))

private theorem monomialBasis_apply459 (n : ℕ) :
    monomialBasis459 K n = monomial n 1 := Polynomial.ofFinsupp_single _ _

/-- Coefficient-only derivative with the polynomial variable held fixed
at z. This is linear over the original base C. -/
def physicalCoeffDeriv459 (t : K →ₗ[C] L) (z : L) : K[X] →ₗ[C] L :=
  (Finsupp.lsum ℕ (fun n : ℕ => z^n • t)).comp
    ((monomialBasis459 K).repr.toLinearMap.restrictScalars C)

omit [Algebra K L] [IsScalarTower C K L] in
theorem physical_coeff_deriv_monomial459 (t : K →ₗ[C] L) (z : L)
    (n : ℕ) (a : K) :
    physicalCoeffDeriv459 t z (monomial n a) = z^n*t a := by
  change (Finsupp.lsum ℕ (fun n : ℕ => z^n • t)) ((monomialBasis459 K).repr (monomial n a)) = _
  rw [show (monomialBasis459 K).repr (monomial n a) = Finsupp.single n a by
    have h : monomial n a = a • (monomialBasis459 K) n := by
      simp [monomialBasis_apply459,Polynomial.smul_monomial]
    rw [h,map_smul,Module.Basis.repr_self]
    simp]
  simp [smul_eq_mul]

omit [IsScalarTower C K L] in
theorem physical_coeff_deriv_leibniz459 (t : K →ₗ[C] L) (z : L)
    (ht : ∀ a b, t (a*b) = algebraMap K L a*t b+algebraMap K L b*t a)
    (p q : K[X]) :
    physicalCoeffDeriv459 t z (p*q) =
      aeval z p * physicalCoeffDeriv459 t z q + aeval z q * physicalCoeffDeriv459 t z p := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp [add_mul,mul_add,h₁,h₂]; ring
  | monomial n a =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => simp [add_mul,mul_add,h₁,h₂]; ring
    | monomial m b =>
      simp [monomial_mul_monomial,physical_coeff_deriv_monomial459,aeval_monomial,ht,pow_add]
      ring

#print axioms physical_coeff_deriv_leibniz459
end
end RectangularH3.FortyEight.SmallWide
