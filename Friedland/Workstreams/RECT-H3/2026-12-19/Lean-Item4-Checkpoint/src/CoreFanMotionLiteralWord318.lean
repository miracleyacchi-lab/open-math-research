import CoreFanLiteralRankOpen294
import CoreFanMotionThirdGraph317

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial
noncomputable section

/-- The descended word and the true third coordinates satisfy the full
literal tangent test, including all third-factor radial equations. -/
theorem literal_kernel_of_descended_word318 {a b c r : ℕ}
    (m : Mark293 a b c r)
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (F : Matrix (Fin a × Fin b) (Fin r) ℂ)
    (hDesc : T * (Matrix.of m.z).transpose=F)
    (hx : ∀ i j, ∑ k, m.y i k * F (j,k) i=0)
    (hy : ∀ i k, ∑ j, m.x i j * F (j,k) i=0)
    (hz : ∀ i l, ∑ p : Fin a × Fin b, m.x i p.1 * m.y i p.2 * T p l=0) :
    literalJac293 m *ᵥ (fun q => T q.1 q.2)=0 := by
  classical
  funext q
  rcases q with ⟨i,j|k|l⟩
  · simp only [Matrix.mulVec,dotProduct,literalJac293,Matrix.of_apply,Fintype.sum_prod_type,
      ite_mul,zero_mul,Pi.zero_apply]
    rw [Finset.sum_eq_single j]
    · simp only [if_true]
      rw [← hx i j]
      apply Finset.sum_congr rfl
      intro k _
      rw [← hDesc,Matrix.mul_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      simp only [Matrix.transpose_apply,Matrix.of_apply]
      ring
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  · simp only [Matrix.mulVec,dotProduct,literalJac293,Matrix.of_apply,Fintype.sum_prod_type,
      ite_mul,zero_mul,Pi.zero_apply]
    refine Eq.trans ?_ (hy i k)
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single k]
    · simp only [if_true]
      rw [← hDesc,Matrix.mul_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      simp only [Matrix.transpose_apply,Matrix.of_apply]
      ring
    · intro k' _ hk
      simp [Ne.symm hk]
    · simp
  · simp only [Matrix.mulVec,dotProduct,literalJac293,Matrix.of_apply,Fintype.sum_prod_type,
      ite_mul,zero_mul,Pi.zero_apply]
    have h := hz i l
    rw [Fintype.sum_prod_type] at h
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_eq_single l]
    · simp
    · intro l' _ hl
      simp [Ne.symm hl]
    · simp

#print axioms literal_kernel_of_descended_word318
end
end RectangularH3.FortyEight.SmallWide
