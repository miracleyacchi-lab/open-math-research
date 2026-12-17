import PaperBlockRank85
import PaperPivotPartition85

/-! Real first-order kernel motion for an arbitrary finite matrix at
maximum rank along the affine line. Pivoting uses its actual entries. -/
namespace RectangularH3.Paper
open Matrix Module
open scoped Matrix
variable {K P F R : Type} [Field K] [Infinite K]
  [Fintype P] [DecidableEq P] [Fintype F] [Fintype R]

theorem split_rank_jet85 (M N : Matrix (P ⊕ R) (P ⊕ F) K)
    (hM : M.toBlocks₁₁.det ≠ 0)
    (hr : ∀ t : K, (M+t•N).rank ≤ Fintype.card P)
    (f : P ⊕ F → K) (hf : M *ᵥ f = 0) :
    ∃ δ : P ⊕ F → K, M *ᵥ δ + N *ᵥ f = 0 := by
  let p : Matrix P Unit K := Matrix.of fun i _ => f (.inl i)
  let q : Matrix F Unit K := Matrix.of fun i _ => f (.inr i)
  have ht : M.toBlocks₁₁*p+M.toBlocks₁₂*q=0 := by
    have h := hf
    rw [← Matrix.fromBlocks_toBlocks M,Matrix.fromBlocks_mulVec] at h
    apply Matrix.ext
    intro i u
    exact congrFun h (.inl i)
  obtain ⟨dp,dq,hp,hq⟩ := affine_block_derivative84
    M.toBlocks₁₁ N.toBlocks₁₁ M.toBlocks₁₂ N.toBlocks₁₂
    M.toBlocks₂₁ N.toBlocks₂₁ M.toBlocks₂₂ N.toBlocks₂₂
    hM (fun t => block_rank_bound85 M N t (hr t)) p q ht
  refine ⟨Sum.elim (fun i => dp i ()) (fun i => dq i ()),?_⟩
  rw [← Matrix.fromBlocks_toBlocks M,← Matrix.fromBlocks_toBlocks N,
    Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
  funext i
  rcases i with i|i
  · exact congrArg (fun T : Matrix P Unit K => T i ()) hp
  · exact congrArg (fun T : Matrix R Unit K => T i ()) hq

section Unsplit
variable {I J : Type} [Fintype I] [Fintype J]

omit [Infinite K] [Fintype I] in
theorem reindex_mulVec85 {A B : Type} [Fintype B]
    (M : Matrix I J K) (a : A ≃ I) (b : B ≃ J) (f : J → K) :
    M.submatrix a b *ᵥ (f ∘ b) = (M *ᵥ f) ∘ a := by
  funext x
  exact Fintype.sum_equiv b _ _ (fun _ => rfl)

theorem maximum_rank_jet85 (M N : Matrix I J K)
    (hr : ∀ t : K, (M+t•N).rank ≤ M.rank)
    (f : J → K) (hf : M *ᵥ f = 0) :
    ∃ δ : J → K, M *ᵥ δ + N *ᵥ f = 0 := by
  classical
  obtain ⟨r,c,hp⟩ := pivotBlock85 M
  let : Fintype (pivotRest85 r) := (inferInstance : Fintype {j : I // j ∉ Set.range r})
  let : Fintype (pivotRest85 c) := (inferInstance : Fintype {j : J // j ∉ Set.range c})
  let e := pivotPartition85 r
  let g := pivotPartition85 c
  let A := M.submatrix e g
  let B := N.submatrix e g
  have hR (t : K) : (A+t•B).rank ≤ Fintype.card (Fin M.rank) := by
    have he : A+t•B = (M+t•N).submatrix e g := rfl
    rw [he, Matrix.rank_submatrix, Fintype.card_fin]
    exact hr t
  have hk : A *ᵥ (f ∘ g)=0 := by
    rw [show A = M.submatrix e g from rfl, reindex_mulVec85, hf]
    rfl
  obtain ⟨d,hd⟩ := split_rank_jet85 A B hp hR (f ∘ g) hk
  refine ⟨d ∘ g.symm,?_⟩
  have he : (d ∘ g.symm) ∘ g = d := by
    funext i
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rw [← he,show A = M.submatrix e g from rfl,
    show B = N.submatrix e g from rfl,reindex_mulVec85,reindex_mulVec85] at hd
  funext i
  have h := congrFun hd (e.symm i)
  simpa only [Pi.add_apply,Pi.zero_apply,Function.comp_apply,Equiv.apply_symm_apply] using h
end Unsplit

#print axioms maximum_rank_jet85
end RectangularH3.Paper
