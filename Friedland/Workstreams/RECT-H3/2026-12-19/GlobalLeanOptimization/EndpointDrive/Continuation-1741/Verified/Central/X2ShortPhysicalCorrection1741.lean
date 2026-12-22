import X2QuarticPhysicalRow0245
import X2OrderedRectangularLift0945

namespace RectangularH3.X2
open MvPolynomial G29OneTarget
open scoped TensorProduct BigOperators

/-- The original next-owner contribution in short (54), for a next
owner whose actual first factor has the same two outgoing velocities.
The mixed relation δ=ηθρ is used, so the extra η pole is cancelled in
the numerator *before* any denominator is chosen. This uses the
literal next-owner y vector and the original evaluation mark's z. -/
theorem short_physical_correction1741
    {a b c r : ℕ} {N I J : Type*} [Fintype N]
    (g : Fin a) (P : (Fin b → ℂ) →ₗ[ℂ] (I → ℂ))
    (Q : (Fin c → ℂ) →ₗ[ℂ] (J → ℂ))
    (x : Fin r→Fin a→ℂ) (y : Fin r→Fin b→ℂ) (z : Fin r→Fin c→ℂ)
    (pn : N→Fin r) (u : Fin r) (v : N→ℂ)
    (head nx dirA dirB : Fin a→ℂ) (s₀ s₁ va high : N→ℂ) :
    let XN (t : Fin 3→ℂ) (j : N) (i : Fin a) :=
      (s₀ j + t 0 * s₁ j) * nx i + t 1 *
        (va j * dirA i + (t 0)⁻¹ * high j * dirB i)
    let M (ij : I×J) : MvPolynomial (Fin 3) ℂ :=
      ∑ j, (X 0 * X 2 * (C (s₀ j) + X 0*C (s₁ j))*C (nx g) +
        X 0*X 2*X 1*C (va j*dirA g) +
        X 2*X 1*C (high j*dirB g)) * C (v j * P (y (pn j)) ij.1 * Q (z u) ij.2)
    (∀ ij, eval 0 (M ij) = 0) ∧
    ∀ (t : Fin 3→ℂ), t 0 ≠ 0 → t 1 ≠ 0 →
      let δ := t 0*t 1*t 2
      (∀ j i, x (pn j) i = head i + δ * XN t j i) →
      (∀ j i, x (pn j) i - head i = δ * XN t j i) ∧
      ∀ ij, eval t (M ij) = (δ/t 1) * (∑ j, v j *
        (XN t j g * P (y (pn j)) ij.1 * Q (z u) ij.2)) := by
  intro XN M
  constructor
  · intro ij
    simp [M, map_sum]
  · intro t hη hθ δ hx
    refine ⟨fun j i => ?_,?_⟩
    · rw [hx,add_sub_cancel_left]
    · intro ij
      rw [Finset.mul_sum]
      simp only [M,map_sum,map_add,map_mul,eval_X,eval_C]
      apply Finset.sum_congr rfl
      intro j _
      simp only [δ,XN]
      field_simp [hη,hθ]; ring

#print axioms short_physical_correction1741
end RectangularH3.X2
