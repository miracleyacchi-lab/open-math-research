import CoreFanAmbientQuotient348
import CoreFanFlagArcCompat355

/-! In a frozen-complement chart the derivative is determined by the
actual product velocities. This also makes the limitation explicit:
a fixed complementary column has zero derivative in that chart. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix Filter
open scoped Topology BigOperators
noncomputable section
variable {J Q P : Type 0} [Fintype J] [Fintype Q]
  [DecidableEq J] [DecidableEq Q]

omit [DecidableEq J] [DecidableEq Q] in
theorem physical_mul_quot_basis371 (F : Matrix Q (J ⊕ Q) ℂ)
    (B : Matrix (J ⊕ Q) J ℂ) (C : Matrix (J ⊕ Q) Q ℂ) :
    F * fanQuotientBasis348 B C =
      Matrix.of (fun i => Sum.elim ((F*B) i) ((F*C) i)) := by
  ext i p
  cases p <;> simp [Matrix.mul_apply,fanQuotientBasis348]

theorem physical_frozen_quotient_values371
    (B : Matrix (J ⊕ Q) J ℂ) (C : Matrix (J ⊕ Q) Q ℂ)
    (hU : IsUnit (fanQuotientBasis348 B C).det) :
    let F := fanQuotientTail348 (fanQuotientBasis348 B C)⁻¹
    F*B=0 ∧ F*C=1 := by
  let U := fanQuotientBasis348 B C
  let F := fanQuotientTail348 U⁻¹
  have hL : F * U = fanQuotientTail348 (1 : Matrix (J ⊕ Q) (J ⊕ Q) ℂ) := by
    have h := congrArg fanQuotientTail348 (Matrix.nonsing_inv_mul U hU)
    exact h
  rw [show U = fanQuotientBasis348 B C from rfl,physical_mul_quot_basis371] at hL
  change F*B=0 ∧ F*C=1
  constructor
  · ext i j
    have hh := congrFun (congrFun hL i) (.inl j)
    simpa [fanQuotientTail348,Matrix.one_apply] using hh
  · ext i j
    have hh := congrFun (congrFun hL i) (.inr j)
    simpa [fanQuotientTail348,Matrix.one_apply] using hh

/-- Exact derivative of the common literal quotient with a fixed
complement, evaluated on an arbitrary fixed physical column family. -/
theorem physical_frozen_quotient_jet371
    (B : ℂ → Matrix (J ⊕ Q) J ℂ) (C : Matrix (J ⊕ Q) Q ℂ)
    (dB : Matrix (J ⊕ Q) J ℂ) (dF : Matrix Q (J ⊕ Q) ℂ)
    (hU₀ : IsUnit (fanQuotientBasis348 (B 0) C).det)
    (hU : ∀ᶠ t : ℂ in 𝓝 0, IsUnit (fanQuotientBasis348 (B t) C).det)
    (hB : ∀ i j, HasDerivAt (fun t => B t i j) (dB i j) 0)
    (hF : ∀ i j, HasDerivAt
      (fun t => fanQuotientTail348 (fanQuotientBasis348 (B t) C)⁻¹ i j) (dF i j) 0)
    (V : Matrix (J ⊕ Q) P ℂ) :
    let F := fanQuotientTail348 (fanQuotientBasis348 (B 0) C)⁻¹
    dF * V =
      -(F * dB) * ((fanQuotientBasis348 (B 0) C)⁻¹ * V).submatrix Sum.inl id := by
  classical
  let U := fanQuotientBasis348 (B 0) C
  let F (t : ℂ) := fanQuotientTail348 (fanQuotientBasis348 (B t) C)⁻¹
  have hBk : dF * B 0 + F 0 * dB = 0 := by
    ext i j
    have h := fan_matrix_entry_deriv355 F B dF dB hF hB i j
    have hz : (fun t => (F t * B t) i j) =ᶠ[𝓝 (0:ℂ)] fun _ => 0 :=
      hU.mono fun t ht =>
        congrFun (congrFun (physical_frozen_quotient_values371 (B t) C ht).1 i) j
    simpa using h.unique ((hasDerivAt_const (0:ℂ) (0:ℂ)).congr_of_eventuallyEq hz)
  have hCk : dF * C = 0 := by
    ext i j
    have h := fan_matrix_entry_deriv355 F (fun _ => C) dF 0 hF
      (fun i j => hasDerivAt_const (0:ℂ) (C i j)) i j
    have hz : (fun t => (F t * C) i j) =ᶠ[𝓝 (0:ℂ)] fun _ => (1 : Matrix Q Q ℂ) i j :=
      hU.mono fun t ht => congrFun (congrFun (physical_frozen_quotient_values371 (B t) C ht).2 i) j
    simpa using h.unique
      ((hasDerivAt_const (0:ℂ) ((1 : Matrix Q Q ℂ) i j)).congr_of_eventuallyEq hz)
  have hB' : dF * B 0 = -(F 0 * dB) := eq_neg_of_add_eq_zero_left hBk
  have hU' : dF * U = Matrix.of (fun i => Sum.elim (-(F 0 * dB) i) 0) := by
    rw [show U = fanQuotientBasis348 (B 0) C from rfl,physical_mul_quot_basis371,hB',hCk]
    rfl
  have hV : V = U * (U⁻¹ * V) := by rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hU₀,Matrix.one_mul]
  change dF * V = -(F 0 * dB) * (U⁻¹ * V).submatrix Sum.inl id
  conv_lhs => rw [hV,← Matrix.mul_assoc,hU']
  ext i j
  simp [Matrix.mul_apply,Fintype.sum_sum_type]

#print axioms physical_frozen_quotient_jet371
end
end RectangularH3.FortyEight.SmallWide
