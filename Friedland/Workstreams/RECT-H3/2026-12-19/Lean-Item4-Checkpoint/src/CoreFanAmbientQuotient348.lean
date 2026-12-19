import CoreFanRationalGuard286
import CoreFanRecordDominance286
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A polynomial family of literal marked products has an ordinary
rational quotient on a fixed complementary-column chart. Its value at
the supplied physical witness is exactly the quotient used to certify the
guard, not merely some unspecified quotient with the right rank. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial RectangularH3.Contact
noncomputable section
variable {σ J Q : Type} [Fintype J] [Fintype Q]
variable [DecidableEq J] [DecidableEq Q]

def fanQuotientBasis348 {A : Type} (B : Matrix (J ⊕ Q) J A) (C : Matrix (J ⊕ Q) Q A) :
    Matrix (J ⊕ Q) (J ⊕ Q) A := Matrix.of fun i => Sum.elim (B i) (C i)

def fanQuotientTail348 {A : Type} (B : Matrix (J ⊕ Q) (J ⊕ Q) A) :
    Matrix Q (J ⊕ Q) A := B.submatrix Sum.inr id

omit [Fintype J] [Fintype Q] [DecidableEq J] [DecidableEq Q] in
theorem fan_quotient_basis_map348
    (B : Matrix (J ⊕ Q) J (MvPolynomial σ ℂ))
    (C₀ : Matrix (J ⊕ Q) Q ℂ) (x : σ → ℂ) :
    (fanQuotientBasis348 B (C₀.map C)).map (eval x) =
      fanQuotientBasis348 (B.map (eval x)) C₀ := by
  ext i j
  cases j <;> simp [fanQuotientBasis348]

theorem fan_quotient_chart_exact348 (B : Matrix (J ⊕ Q) J ℂ)
    (C₀ : Matrix (J ⊕ Q) Q ℂ) (M : Matrix Q (J ⊕ Q) ℂ)
    (hB : M*B=0) (hC : M*C₀=1)
    (hdet : (fanQuotientBasis348 B C₀).det ≠ 0) :
    fanQuotientTail348 (fanQuotientBasis348 B C₀)⁻¹ = M := by
  classical
  let U := fanQuotientBasis348 B C₀
  have he : M*U = fanQuotientTail348 (1 : Matrix (J ⊕ Q) (J ⊕ Q) ℂ) := by
    ext i j
    rcases j with j | j
    · have hh := congrFun (congrFun hB i) j
      simpa [U,fanQuotientBasis348,fanQuotientTail348,Matrix.mul_apply,Matrix.one_apply] using hh
    · have hh := congrFun (congrFun hC i) j
      simpa [U,fanQuotientBasis348,fanQuotientTail348,Matrix.mul_apply,Matrix.one_apply] using hh
  have hi : IsUnit U.det := isUnit_iff_ne_zero.mpr hdet
  have hh := congrArg (fun A => A*U⁻¹) he
  rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hi,Matrix.mul_one] at hh
  have hTail : fanQuotientTail348 (1 : Matrix (J ⊕ Q) (J ⊕ Q) ℂ) * U⁻¹ =
      fanQuotientTail348 U⁻¹ := by
    ext i j
    simp [fanQuotientTail348,Matrix.mul_apply,Matrix.one_apply]
  rwa [hTail,eq_comm] at hh

theorem fan_quotient_chart_read348
    (B : Matrix (J ⊕ Q) J (MvPolynomial σ ℂ))
    (C₀ : Matrix (J ⊕ Q) Q ℂ) (x : σ → ℂ) :
    let A := fanQuotientBasis348 B (C₀.map C)
    let Ax := fanQuotientBasis348 (B.map (eval x)) C₀
    ∀ i j, eval x (fanQuotientTail348 A.adjugate i j) / eval x A.det =
      fanQuotientTail348 Ax⁻¹ i j := by
  dsimp only
  intro i j
  have he := fan_quotient_basis_map348 B C₀ x
  rw [RingHom.map_det, RingHom.mapMatrix_apply, he]
  have hAdj : eval x (fanQuotientTail348 (fanQuotientBasis348 B (C₀.map C)).adjugate i j) =
      (fanQuotientBasis348 (B.map (eval x)) C₀).adjugate (.inr i) j := by
    change ((eval x).mapMatrix (fanQuotientBasis348 B (C₀.map C)).adjugate) (.inr i) j = _
    rw [RingHom.map_adjugate,RingHom.mapMatrix_apply,he]
  rw [hAdj]
  simp [fanQuotientTail348, Matrix.inv_def, Ring.inverse_eq_inv, div_eq_mul_inv, mul_comm]

#print axioms fan_quotient_chart_exact348
#print axioms fan_quotient_chart_read348
end
end RectangularH3.FortyEight.SmallWide
