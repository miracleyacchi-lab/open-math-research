import PacketFibre

/-! The matrix realizing the successor quotient in SPLIT_LADDER §4.
Fixing this projected matrix preserves its entire label kernel. -/
namespace RectangularH3.Centered
open Matrix
variable {m n b : ℕ}

/-- An actual full row-rank successor admits a projection with that
successor's row space as its exact kernel, in row coordinates. -/
theorem successor_projector112 (U : Matrix (Fin m) (Fin b) ℂ)
    (hu : Function.Surjective U.mulVec) :
    ∃ F : Matrix (Fin b) (Fin b) ℂ,
      U * F = 0 ∧ F * F = F ∧
      ∀ v : Fin b → ℂ, vecMul v F = 0 ↔
        ∃ w : Fin m → ℂ, vecMul w U = v := by
  obtain ⟨J,hJ⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hu
  let F : Matrix (Fin b) (Fin b) ℂ := 1 - J * U
  have hf : U * F = 0 := by
    simp [F, Matrix.mul_sub, ← Matrix.mul_assoc U J U, hJ]
  refine ⟨F,hf,?_,?_⟩
  · change (1 - J * U) * F = F
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hf, Matrix.mul_zero, sub_zero]
  · intro v
    constructor
    · intro hv
      use vecMul v J
      have h : vecMul v F = v - vecMul v (J * U) := by simp [F,vecMul_sub]
      rw [hv] at h
      rw [vecMul_vecMul]
      exact (sub_eq_zero.mp h.symm).symm
    · rintro ⟨w,rfl⟩
      rw [vecMul_vecMul,hf]
      simp

/-- Equality of actual successor projections preserves the exact
space of donor coefficients annihilated by the successor quotient. -/
theorem successor_label_kernel112
    (Y Z : Matrix (Fin n) (Fin b) ℂ) (F : Matrix (Fin b) (Fin b) ℂ)
    (h : Y * F = Z * F) (w : Fin n → ℂ) :
    vecMul (vecMul w Y) F = 0 ↔ vecMul (vecMul w Z) F = 0 := by
  rw [vecMul_vecMul, vecMul_vecMul, h]

#print axioms successor_projector112
#print axioms successor_label_kernel112

end RectangularH3.Centered
