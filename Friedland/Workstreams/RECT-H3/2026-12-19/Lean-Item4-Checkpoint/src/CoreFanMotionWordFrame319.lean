import CoreFanMotionThirdGraph317
import CoreFanMotionReadout293

namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K H W V : Type*} [Field K] [Fintype H] [Fintype W] [DecidableEq W]
variable {C : H ⊕ W → Type*} [∀ i, Fintype (C i)]

/-- A true fixed-pair Gale word has no component on the moving relation
columns. Its complement readout is exactly the original free-label word. -/
theorem actual_gale_word_frame319 (basis : (i : H ⊕ W) → C i → V → K)
    (Γ : Matrix H (H ⊕ W) K) (f : Matrix ((i : H ⊕ W) × C i) Unit K)
    (hf : fixedPairGale basis Γ*f=0) :
    let A := Γ.submatrix _root_.id Sum.inl
    let G := Γ.submatrix _root_.id Sum.inr
    let B : Matrix (H ⊕ W) (H ⊕ W) K := Matrix.fromBlocks A.transpose 0 G.transpose 1
    let P : Matrix W (H ⊕ W) K := Matrix.of fun i j =>
      match j with | .inl _ => 0 | .inr k => (1 : Matrix W W K) i k
    let F := pairValues basis f
    let T := F.submatrix _root_.id Sum.inr
    F*B=T*P := by
  dsimp only
  let A := Γ.submatrix _root_.id Sum.inl
  let G := Γ.submatrix _root_.id Sum.inr
  let B : Matrix (H ⊕ W) (H ⊕ W) K := Matrix.fromBlocks A.transpose 0 G.transpose 1
  let P : Matrix W (H ⊕ W) K := Matrix.of fun i j =>
    match j with | .inl _ => 0 | .inr k => (1 : Matrix W W K) i k
  let F := pairValues basis f
  let T := F.submatrix _root_.id Sum.inr
  have hleft (v : V) (h : H) : (F*B) v (.inl h)=0 := by
    have hh : (fixedPairGale basis Γ*f) (h,v) ()=0 := by rw [hf]; rfl
    rw [fixedPairGale_row] at hh
    simp only [Matrix.mul_apply,Fintype.sum_sum_type,B,Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₁,A,G,Matrix.transpose_apply,Matrix.submatrix_apply,id_eq]
    rw [Fintype.sum_sum_type] at hh
    simpa only [F,pairValues,Matrix.of_apply,mul_comm] using hh
  apply Matrix.ext
  intro v j
  cases j with
  | inl h =>
    change (F*B) v (.inl h)=(T*P) v (.inl h)
    rw [hleft]
    simp [T,P,Matrix.mul_apply]
  | inr i =>
    change (F*B) v (.inr i)=(T*P) v (.inr i)
    simp [B,P,T,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply,mul_ite]

#print axioms actual_gale_word_frame319
end
end RectangularH3.Projective.MotionLift
