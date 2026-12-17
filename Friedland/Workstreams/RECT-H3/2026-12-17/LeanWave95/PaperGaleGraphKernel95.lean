import PaperGaleVelocityLinear94

/-! The actual support is the graph kernel in the physical row partition.
Neither a complementary support plane nor a general-position hypothesis
is needed. -/
namespace RectangularH3.Paper
open Matrix Module
open scoped Matrix BigOperators
variable {K E I P R F : Type} [Field K]
  [Fintype I] [Fintype P] [DecidableEq P] [Fintype E] [Fintype F] [Fintype R]

def physicalGraphResidual95 (e : P ⊕ R ≃ E) (C : Matrix R P K) :
    (E → K) →ₗ[K] (R → K) := by
  let top : (E → K) →ₗ[K] (P → K) :=
    { toFun := fun x p => x (e (.inl p))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let bot : (E → K) →ₗ[K] (R → K) :=
    { toFun := fun x r => x (e (.inr r))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact bot - C.mulVecLin.comp top

omit [Fintype E] in
theorem physical_graph_kernel95
    {L : I → Submodule K (E → K)} (f : ∀ i,L i)
    (S : Submodule K (E → K)) (hm : ∀ i, (f i : E → K) ∈ S)
    (hspan : Submodule.span K (Set.range (fun i => (⟨f i,hm i⟩ : S))) = ⊤)
    (e : P ⊕ R ≃ E) (q : P ⊕ F ≃ I)
    (hsize : (galeSupport92 f).rank ≤ Fintype.card P)
    (hp : ((galeSupport92 f).submatrix e q).toBlocks₁₁.det ≠ 0) :
    let B := (galeSupport92 f).submatrix e q
    LinearMap.ker (physicalGraphResidual95 e (B.toBlocks₂₁*B.toBlocks₁₁⁻¹)) = S := by
  classical
  let B := (galeSupport92 f).submatrix e q
  let A := B.toBlocks₁₁
  let C := B.toBlocks₂₁*A⁻¹
  let V := physicalGraphResidual95 e C
  have hu := Matrix.nonsing_inv_mul A (Ne.isUnit hp)
  have hC : C*A = B.toBlocks₂₁ := by
    change (B.toBlocks₂₁*A⁻¹)*A = _
    rw [Matrix.mul_assoc,hu,Matrix.mul_one]
  have hr : finrank K (LinearMap.range
      (blockMap83 A B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂)) ≤ Fintype.card P := by
    rw [←blockMap_rank85]
    have he : fromBlocks A B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ =
        (galeSupport92 f).submatrix e q := by
      ext i j
      cases i <;> cases j <;> rfl
    rwa [he,Matrix.rank_submatrix]
  have hraw := constantRank_schur83 A B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ hp hr
  have hD : C*B.toBlocks₁₂ = B.toBlocks₂₂ := by
    have hh := congrArg (fun X : Matrix R F K => A.det⁻¹ • X) hraw
    rw [smul_smul,inv_mul_cancel₀ hp,one_smul] at hh
    calc
      C*B.toBlocks₁₂ = (A.det⁻¹ • (B.toBlocks₂₁*A.adjugate))*B.toBlocks₁₂ := by
        change (B.toBlocks₂₁*A⁻¹)*_ = _
        rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul]
      _ = B.toBlocks₂₂ := (Matrix.smul_mul _ _ _).trans hh.symm
  have hfs (i : I) : V (f i : E → K) = 0 := by
    obtain ⟨j,rfl⟩ := q.surjective i
    funext r
    change B (.inr r) j - (C *ᵥ (fun p => B (.inl p) j)) r = 0
    apply sub_eq_zero.mpr
    cases j with
    | inl j => exact (congrFun (congrFun hC r) j).symm
    | inr j => exact (congrFun (congrFun hD r) j).symm
  change LinearMap.ker V = S
  apply le_antisymm
  · intro x hx
    let y := fun p => x (e (.inl p))
    let u := A⁻¹ *ᵥ y
    have hy : A *ᵥ u = y := by
      rw [show u = A⁻¹ *ᵥ y from rfl, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (Ne.isUnit hp), Matrix.one_mulVec]
    let z : E → K := ∑ j, u j • (f (q (.inl j)) : E → K)
    have hz : z ∈ S := S.sum_mem fun j _ => S.smul_mem _ (hm (q (.inl j)))
    have he : z = x := by
      funext i
      obtain ⟨j,rfl⟩ := e.surjective i
      cases j with
      | inl j =>
        simp only [z,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        change (∑ k, u k * A j k) = y j
        simpa only [Matrix.mulVec,dotProduct,mul_comm] using congrFun hy j
      | inr j =>
        have hzx : (B.toBlocks₂₁ *ᵥ u) = C *ᵥ y := by
          rw [← hC, ← Matrix.mulVec_mulVec,hy]
        have hxx := congrFun (LinearMap.mem_ker.mp hx) j
        change x (e (.inr j)) - (C *ᵥ y) j = 0 at hxx
        simp only [z,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        change (∑ k, u k * B.toBlocks₂₁ j k) = x (e (.inr j))
        simpa only [Matrix.mulVec,dotProduct,mul_comm] using
          (congrFun hzx j).trans (sub_eq_zero.mp hxx).symm
    exact he ▸ hz
  · let W := (LinearMap.ker V).comap S.subtype
    have hW : Submodule.span K (Set.range (fun i => (⟨f i,hm i⟩ : S))) ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact LinearMap.mem_ker.mpr (hfs i)
    rw [hspan] at hW
    intro x hx
    exact hW (show (⟨x,hx⟩ : S) ∈ (⊤ : Submodule K S) from trivial)

#print axioms physical_graph_kernel95
end RectangularH3.Paper
