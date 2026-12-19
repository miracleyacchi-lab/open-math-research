import CoreFanMotionThirdPivot316
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K H W V : Type*} [Field K] [Fintype H] [DecidableEq H]
 [Fintype W] [DecidableEq W]

/-- A normalized Gale pivot at zero suffices; the first-order coefficient
direction need not keep that block equal to the identity away from zero. -/
theorem normalized_gale_third_graph317
    (A : Matrix H H K[X]) (G : Matrix H W K[X]) (hA : atParam A 0=1) :
    let B : Matrix (H ⊕ W) (H ⊕ W) K[X] := Matrix.fromBlocks A.transpose 0 G.transpose 1
    let P : Matrix W (H ⊕ W) K := Matrix.of fun i j =>
      match j with | .inl _ => 0 | .inr k => (1 : Matrix W W K) i k
    let d := B.det
    let N := P.map Polynomial.C * B.adjugate
    d.eval 0=1 ∧
      ∀ t : K, d.eval t≠0 → ∀ T : Matrix V W K, ∀ F : Matrix V (H ⊕ W) K,
        F*(atParam B t)=T*P →
        T*((d.eval t)⁻¹ • atParam N t)=F := by
  dsimp only
  let B : Matrix (H ⊕ W) (H ⊕ W) K[X] := Matrix.fromBlocks A.transpose 0 G.transpose 1
  let P : Matrix W (H ⊕ W) K := Matrix.of fun i j =>
    match j with | .inl _ => 0 | .inr k => (1 : Matrix W W K) i k
  have hD : B.det.eval 0=1 := by
    rw [eval_det]
    have he : atParam B 0=Matrix.fromBlocks (1 : Matrix H H K) 0 (atParam G 0).transpose 1 := by
      apply Matrix.ext
      rintro (i|i) (j|j)
      · change ((atParam A 0).transpose) i j=(1 : Matrix H H K) i j
        rw [hA,Matrix.transpose_one]
      · simp [B,atParam]
      · rfl
      · by_cases h : i=j <;> simp [B,atParam,h]
    rw [he,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,Matrix.det_one,mul_one]
  exact ⟨hD,fun t ht T F h => ((genuine_third_pivot_arc316 (V:=V) B P
     (by rw [← eval_det,hD]; exact one_ne_zero)).2 t ht T F h).2⟩

#print axioms normalized_gale_third_graph317
end
end RectangularH3.Projective.MotionLift
