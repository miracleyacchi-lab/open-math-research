import FortyEightTrace

/-! Balanced frame equations imply the projector assumptions. Normalization
uses (ρ/N) Aᴴ A = 1; no spectral theorem or full-spark limit is needed. -/
namespace RectangularH3.FortyEight
open Matrix Module
open scoped Matrix
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

def UnitTight (A : Matrix I J ℂ) : Prop :=
  (((Fintype.card J : ℝ) / Fintype.card I : ℝ) : ℂ) • (Aᴴ * A) = 1 ∧
  ∀ i, (A * Aᴴ) i i = 1

theorem tight_frame_projection (A : Matrix I J ℂ) (h : UnitTight A) :
    finrank ℂ (LinearMap.range A.mulVecLin) = Fintype.card J ∧
    BalancedProjection (LinearMap.range A.mulVecLin) := by
  let w : ℝ := (Fintype.card J : ℝ) / Fintype.card I
  let L := (w:ℂ) • Aᴴ
  have hL : L * A = 1 := by unfold L; rw [Matrix.smul_mul]; exact h.1
  have hi : Function.Injective A.mulVecLin := by
    intro u v huv
    change A *ᵥ u = A *ᵥ v at huv
    have he := congrArg (fun x => L *ᵥ x) huv
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hL,
      Matrix.one_mulVec, Matrix.one_mulVec] at he
  have hr : finrank ℂ (LinearMap.range A.mulVecLin) = Fintype.card J := by
    rw [LinearMap.finrank_range_of_inj hi, finrank_pi]
  refine ⟨hr,A * L,?_,?_,?_,?_⟩
  · unfold L
    rw [Matrix.mul_smul,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Complex.star_def,Complex.conj_ofReal]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc A L A, hL,Matrix.mul_one]
  · rintro _ ⟨u,rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc, hL,Matrix.mul_one]
  · intro i
    unfold L
    rw [Matrix.mul_smul, Matrix.smul_apply, h.2, smul_eq_mul, mul_one,
      Complex.ofReal_re, hr]

#print axioms tight_frame_projection
end RectangularH3.FortyEight
