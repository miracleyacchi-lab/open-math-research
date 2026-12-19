import CoreFanMotionFullKernel323
import CoreFanMotionPhysicalSeed321

namespace RectangularH3.Projective.MotionLift
open Matrix
noncomputable section
variable {K H W V : Type*} [Field K] [Fintype H] [DecidableEq H] [Fintype W]
  [DecidableEq W]

/-- A Gale matrix constructed from the literal third marks and an invertible
minor of those marks. The normalization fixes the dependent label block. -/
def normalizedSeedGale341 (Z : Matrix W (H ⊕ W) K) : Matrix H (H ⊕ W) K :=
  Matrix.of fun i j => match j with
    | .inl h => (1 : Matrix H H K) i h
    | .inr w => -((Z.submatrix _root_.id Sum.inr)⁻¹ * Z.submatrix _root_.id Sum.inl) w i

def freeLabelReadout341 : Matrix W (H ⊕ W) K :=
  Matrix.of fun i j => match j with
    | .inl _ => 0
    | .inr w => (1 : Matrix W W K) i w

theorem normalized_seed_gale341 (Z : Matrix W (H ⊕ W) K)
    (hS : IsUnit (Z.submatrix _root_.id Sum.inr).det) :
    let Γ := normalizedSeedGale341 Z
    let S := Z.submatrix _root_.id Sum.inr
    let P := freeLabelReadout341 (K:=K) (H:=H) (W:=W)
    Γ.submatrix _root_.id Sum.inl = 1 ∧
    Γ.rank = Fintype.card H ∧
    Z * Γ.transpose = 0 ∧
    Z * Matrix.fromBlocks (1 : Matrix H H K) 0
      (Γ.submatrix _root_.id Sum.inr).transpose 1 = S * P := by
  classical
  dsimp only
  let Γ := normalizedSeedGale341 Z
  let S := Z.submatrix _root_.id Sum.inr
  let A := Z.submatrix _root_.id Sum.inl
  let P := freeLabelReadout341 (K:=K) (H:=H) (W:=W)
  have hp : Γ.submatrix _root_.id Sum.inl = 1 := rfl
  have hg : (Γ.submatrix _root_.id Sum.inr).transpose = -(S⁻¹ * A) := rfl
  have hc : A + S * (-(S⁻¹ * A)) = 0 := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc S S⁻¹ A,
      Matrix.mul_nonsing_inv _ hS, Matrix.one_mul, add_neg_cancel]
  have h0 : Z * Γ.transpose = 0 := by
    ext w i
    have hh := congrFun (congrFun hc w) i
    simpa [Γ, normalizedSeedGale341, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.one_apply, mul_ite, A, S] using hh
  refine ⟨hp, (rank_le_card_height _).antisymm ?_, h0, ?_⟩
  · have hh := Matrix.rank_submatrix_le Γ _root_.id Sum.inl
    rw [hp, Matrix.rank_one] at hh
    exact hh
  · ext w j
    cases j with
    | inl i =>
      have hh := congrFun (congrFun h0 w) i
      simpa [Γ, normalizedSeedGale341, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.one_apply, mul_ite, P, freeLabelReadout341, S] using hh
    | inr i =>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, mul_ite, freeLabelReadout341]

/-- Any actual word made from the literal third marks has zero Gale columns
and an exact free-block value; no second conormal is substituted. -/
theorem descended_seed_gale341 [Fintype V] (Z : Matrix W (H ⊕ W) K)
    (C : Matrix V W K) (hS : IsUnit (Z.submatrix _root_.id Sum.inr).det) :
    let Γ := normalizedSeedGale341 Z
    (C * Z) * Γ.transpose = 0 ∧
      (C * Z).submatrix _root_.id Sum.inr = C * (Z.submatrix _root_.id Sum.inr) := by
  dsimp only
  refine ⟨?_,?_⟩
  · rw [Matrix.mul_assoc, (normalized_seed_gale341 Z hS).2.2.1, Matrix.mul_zero]
  · rfl

#print axioms normalized_seed_gale341
#print axioms descended_seed_gale341
end
end RectangularH3.Projective.MotionLift
