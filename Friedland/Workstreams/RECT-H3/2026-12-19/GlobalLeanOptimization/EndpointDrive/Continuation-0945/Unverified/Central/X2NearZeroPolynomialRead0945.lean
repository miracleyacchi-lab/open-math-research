import X2NearZeroKernel0945

namespace RectangularH3.X2
open Polynomial

variable {k I J H : Type*} [Field k] [Fintype I] [Fintype J]
variable {d : ℕ}

/-- Match the actual normalized cleared polynomial bank at the internal
collision point with the concrete conormal recurrence bank. Both use
exactly the same third-factor evaluations. This is the ε=0 evaluation;
the separate compensation parameter ρ has already been set to 0. -/
theorem near_zero_polynomial_read0945
    (linked : ℕ → Bool) (x link : ℕ → I → k) (xEnd : I → k)
    (τ lam : H → k) (z : H → J → k)
    (Y : H → I → Polynomial k) (R : Fin d → H → I → Polynomial k)
    (hY : ∀ h i, (Y h i).eval 0 = x d i + τ h * xEnd i)
    (hR : ∀ j h i, (R j h i).eval 0 / τ h ^ 2 =
      -(lam h)⁻¹ * x (j.val+1) i +
        if linked j.val then link j.val i + x j.val i / τ h else x j.val i) :
    let M : Matrix (I × J) (H ⊕ (Fin d × H)) (Polynomial k) :=
      fun ij => Sum.elim
        (fun h => Y h ij.1 * C (z h ij.2))
        (fun jh => (R jh.1 jh.2 ij.1 * C ((τ jh.2 ^ 2)⁻¹)) * C (z jh.2 ij.2))
    M.map (Polynomial.eval 0) = nearZeroOwnerReceiver0945 linked x link xEnd τ lam z := by
  intro M
  ext ij l
  cases l with
  | inl h =>
    change (Y h ij.1 * C (z h ij.2)).eval 0 = _
    rw [eval_mul,eval_C,hY]
    rfl
  | inr jh =>
    change ((R jh.1 jh.2 ij.1 * C ((τ jh.2 ^ 2)⁻¹)) * C (z jh.2 ij.2)).eval 0 = _
    rw [eval_mul,eval_mul,eval_C,eval_C,← div_eq_mul_inv,hR]
    rfl

#print axioms near_zero_polynomial_read0945
end RectangularH3.X2
