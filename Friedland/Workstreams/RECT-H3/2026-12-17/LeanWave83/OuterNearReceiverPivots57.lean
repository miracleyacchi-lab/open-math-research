import OuterNearReceiverClear56

namespace RectangularH3.PaperOuter44.Receiver
open Matrix Polynomial
open scoped Polynomial

variable {F O R : Type} [Field F] [Fintype O] [Fintype R]
    [DecidableEq O] [DecidableEq R]

/-- Evaluate the same full square row matrix on owner and quotient
probe columns. No invertibility of the probe matrix is assumed. -/
theorem det_of_owner_quotient_pivots (M T : Matrix (O ⊕ R) (O ⊕ R) F)
    (zero : (M*T).toBlocks₁₂ = 0)
    (owner : (M*T).toBlocks₁₁.det ≠ 0)
    (quotient : (M*T).toBlocks₂₂.det ≠ 0) : M.det ≠ 0 := by
  have eq : M*T = fromBlocks (M*T).toBlocks₁₁ 0
      (M*T).toBlocks₂₁ (M*T).toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (M*T)]
    rw [zero]
  intro h
  have hd : (M*T).det = 0 := by rw [Matrix.det_mul,h,zero_mul]
  rw [eq, Matrix.det_fromBlocks_zero₁₂] at hd
  exact mul_ne_zero owner quotient hd

theorem lift_owner_quotient_pivots [Infinite F]
    (u : Matrix R O F[X]) (A0 A1 : Matrix O (O ⊕ R) F[X])
    (D : Matrix R (O ⊕ R) F[X])
    (T : Matrix (O ⊕ R) (O ⊕ R) F)
    (extra : Finset F)
    (h : let B := ((stack (A0+(X : F[X]) • A1) (D-u*A1)).map (evalRingHom 0))*T
         B.toBlocks₁₂=0 ∧ B.toBlocks₁₁.det≠0 ∧ B.toBlocks₂₂.det≠0) :
    ∃ t : F, t≠0 ∧ t∉extra ∧
      ((stack (A0+(X : F[X]) • A1) (u*A0+(X : F[X]) • D)).map (evalRingHom t)).det ≠ 0 := by
  exact lift_cleared_owner_rows u A0 A1 D
    (det_of_owner_quotient_pivots _ T h.1 h.2.1 h.2.2) extra

#print axioms lift_owner_quotient_pivots
end RectangularH3.PaperOuter44.Receiver
