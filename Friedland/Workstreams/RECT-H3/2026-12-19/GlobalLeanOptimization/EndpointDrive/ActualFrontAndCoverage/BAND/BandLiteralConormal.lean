import BandConormalTransport

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix

variable {K : Type*} [Field K] {a b c r : Nat}
variable (x : Fin r → Fin a → K) (y : Fin r → Fin b → K)
variable (z : Fin r → Fin c → K) (u : TensorIndex a b c → K)

/-- A component of the literal transposed tangent at a third-arm column is
exactly the radial equation for the corresponding stress slice k. -/
theorem literal_third_arm (t : Fin r) (k : Fin c) :
    ((tangentMatrix x y z)ᵀ).mulVec u (t, .inr (.inr k)) =
      ∑ i : Fin a, ∑ j : Fin b, (x t i * y t j) * u (i,j,k) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type,
    tangentMatrix, ite_mul, zero_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [Ne.symm hl]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- The first arm is the stated contraction; it uses the *same* x,y,z,
not a newly sampled collection of compressed equations. -/
theorem literal_first_arm (t : Fin r) (i : Fin a) :
    ((tangentMatrix x y z)ᵀ).mulVec u (t, .inl i) =
      ∑ j : Fin b, ∑ k : Fin c, (y t j * z t k) * u (i,j,k) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type,
    tangentMatrix]
  calc
    _ = ∑ q : Fin a, if i = q then
          (∑ j : Fin b, ∑ k : Fin c, (y t j * z t k) * u (q,j,k)) else 0 := by
      apply Finset.sum_congr rfl
      intro q _
      by_cases hq : i = q <;> simp [hq]
    _ = _ := by simp

end RectangularH3.LowDeficit.BAND

#print axioms RectangularH3.LowDeficit.BAND.literal_third_arm
#print axioms RectangularH3.LowDeficit.BAND.literal_first_arm
