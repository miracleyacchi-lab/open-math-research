import Mathlib

/-! Exact rank identities for actual rectangular block matrices.
These are the linear-algebraic part of the structured rank-stratum
and two-plane pencil arguments; no genericity hypothesis is used. -/

namespace ResearchVerification.Friedland.SchurRank

open Matrix
open scoped BigOperators Matrix

variable {K I J U V : Type*} [Field K]
  [Fintype I] [Fintype J] [Fintype U] [Fintype V]

omit [Fintype I] [Fintype U] in
/-- The two restrictions of a block matrix applied to an actual vector. -/
theorem block_inl (A : Matrix I J K) (B : Matrix I V K)
    (C : Matrix U J K) (D : Matrix U V K) (x : J ⊕ V → K) (i : I) :
    (fromBlocks A B C D).mulVec x (.inl i) =
      A.mulVec (fun j => x (.inl j)) i + B.mulVec (fun j => x (.inr j)) i := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type]

omit [Fintype I] [Fintype U] in
theorem block_inr (A : Matrix I J K) (B : Matrix I V K)
    (C : Matrix U J K) (D : Matrix U V K) (x : J ⊕ V → K) (i : U) :
    (fromBlocks A B C D).mulVec x (.inr i) =
      C.mulVec (fun j => x (.inl j)) i + D.mulVec (fun j => x (.inr j)) i := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type]

omit [Fintype I] [Fintype U] in
/-- Block diagonal rank is additive, including rectangular and empty
blocks. Prove a linear equivalence of the actual range spaces. -/
theorem diagonal_rank (A : Matrix I J K) (D : Matrix U V K) :
    (fromBlocks A (0 : Matrix I V K) (0 : Matrix U J K) D).rank =
      A.rank+D.rank := by
  let M := fromBlocks A (0 : Matrix I V K) (0 : Matrix U J K) D
  let E := LinearEquiv.sumArrowLequivProdArrow I U K K
  let P := LinearMap.range A.mulVecLin
  let Q := LinearMap.range D.mulVecLin
  let S := LinearMap.range M.mulVecLin
  have hleft (x : S) : (E x.val).1 ∈ P := by
    obtain ⟨v,hv⟩ := x.property
    refine ⟨fun j => v (.inl j),?_⟩
    funext i
    have H := congrFun hv (.inl i)
    change M.mulVec v (.inl i)=x.val (.inl i) at H
    change A.mulVec (fun j => v (.inl j)) i=x.val (.inl i)
    simpa only [M,block_inl,zero_mulVec,Pi.zero_apply,add_zero] using H
  have hright (x : S) : (E x.val).2 ∈ Q := by
    obtain ⟨v,hv⟩ := x.property
    refine ⟨fun j => v (.inr j),?_⟩
    funext i
    have H := congrFun hv (.inr i)
    change M.mulVec v (.inr i)=x.val (.inr i) at H
    change D.mulVec (fun j => v (.inr j)) i=x.val (.inr i)
    simpa only [M,block_inr,zero_mulVec,Pi.zero_apply,zero_add] using H
  let f : S →ₗ[K] P × Q := {
    toFun := fun x => (⟨(E x.val).1,hleft x⟩,⟨(E x.val).2,hright x⟩)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply E.injective
    apply Prod.ext
    · exact congrArg (fun z : P × Q => z.1.val) h
    · exact congrArg (fun z : P × Q => z.2.val) h
  have hsurj : Function.Surjective f := by
    rintro ⟨a,d⟩
    obtain ⟨x,hx⟩ := a.property
    obtain ⟨y,hy⟩ := d.property
    let v : J ⊕ V → K := Sum.elim x y
    refine ⟨⟨M.mulVecLin v,⟨v,rfl⟩⟩,?_⟩
    apply Prod.ext
    · apply Subtype.ext
      funext i
      change M.mulVec v (.inl i)=a.val i
      simpa only [M,block_inl,v,Sum.elim_inl,zero_mulVec,Pi.zero_apply,add_zero,Matrix.mulVecLin_apply] using congrFun hx i
    · apply Subtype.ext
      funext i
      change M.mulVec v (.inr i)=d.val i
      simpa only [M,block_inr,v,Sum.elim_inr,zero_mulVec,Pi.zero_apply,zero_add,Matrix.mulVecLin_apply] using congrFun hy i
  change Module.finrank K S=Module.finrank K P+Module.finrank K Q
  exact (LinearEquiv.ofBijective f ⟨hinj,hsurj⟩).finrank_eq.trans Module.finrank_prod

omit [Fintype I] [Fintype U] in
/-- A triangular block matrix has rank at least the sum of the
two diagonal ranks. Off-diagonal entries need not be independent. -/
theorem upper_rank_ge (A : Matrix I J K) (B : Matrix I V K) (D : Matrix U V K) :
    A.rank+D.rank ≤ (fromBlocks A B (0 : Matrix U J K) D).rank := by
  let M := fromBlocks A B (0 : Matrix U J K) D
  let P := LinearMap.range A.mulVecLin
  let Q := LinearMap.range D.mulVecLin
  let S := LinearMap.range M.mulVecLin
  have hright (x : S) : (fun i : U => x.val (.inr i)) ∈ Q := by
    obtain ⟨v,hv⟩ := x.property
    refine ⟨fun j => v (.inr j),?_⟩
    funext i
    have H := congrFun hv (.inr i)
    change M.mulVec v (.inr i)=x.val (.inr i) at H
    change D.mulVec (fun j => v (.inr j)) i=x.val (.inr i)
    simpa only [M,block_inr,zero_mulVec,Pi.zero_apply,zero_add] using H
  let f : S →ₗ[K] Q := {
    toFun := fun x => ⟨fun i => x.val (.inr i),hright x⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hf : Function.Surjective f := by
    intro d
    obtain ⟨y,hy⟩ := d.property
    let v : J ⊕ V → K := Sum.elim 0 y
    refine ⟨⟨M.mulVecLin v,⟨v,rfl⟩⟩,?_⟩
    apply Subtype.ext
    funext i
    change M.mulVec v (.inr i)=d.val i
    simpa only [M,block_inr,v,Sum.elim_inr,zero_mulVec,Pi.zero_apply,zero_add,Matrix.mulVecLin_apply] using congrFun hy i
  have hin (a : P) : Sum.elim a.val (0 : U → K) ∈ S := by
    obtain ⟨x,hx⟩ := a.property
    refine ⟨Sum.elim x 0,?_⟩
    funext i
    rcases i with i|i
    · change M.mulVec (Sum.elim x 0) (.inl i)=a.val i
      change (fromBlocks A B (0 : Matrix U J K) D).mulVec (Sum.elim x 0) (.inl i)=a.val i
      rw [block_inl]
      change A.mulVec x i+B.mulVec (0 : V → K) i=a.val i
      rw [mulVec_zero,Pi.zero_apply,add_zero]
      simpa only [Matrix.mulVecLin_apply] using congrFun hx i
    · change M.mulVec (Sum.elim x 0) (.inr i)=0
      change (fromBlocks A B (0 : Matrix U J K) D).mulVec (Sum.elim x 0) (.inr i)=0
      rw [block_inr]
      change (0 : Matrix U J K).mulVec x i+D.mulVec (0 : V → K) i=0
      simp
  let g : P →ₗ[K] S := {
    toFun := fun a => ⟨Sum.elim a.val 0,hin a⟩
    map_add' := by intro a b; apply Subtype.ext; funext i; cases i <;> simp
    map_smul' := by intro c a; apply Subtype.ext; funext i; cases i <;> simp }
  have hg (a : P) : g a ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker]
    rfl
  let g' : P →ₗ[K] LinearMap.ker f := g.codRestrict _ hg
  have hinj : Function.Injective g' := by
    intro a b h
    apply Subtype.ext
    funext i
    exact congrArg (fun x : LinearMap.ker f => x.val.val (.inl i)) h
  have H := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf,finrank_top] at H
  have H' := LinearMap.finrank_le_finrank_of_injective hinj
  change Module.finrank K P+Module.finrank K Q ≤ Module.finrank K S
  omega

/-- Exact Schur rank identity for any invertible square pivot,
not only a generically invertible one. -/
theorem schur_rank [DecidableEq I] [DecidableEq U] [DecidableEq V]
    (A : Matrix I I K) (B : Matrix I V K) (C : Matrix U I K)
    (D : Matrix U V K) [Invertible A] :
    (fromBlocks A B C D).rank =
      Fintype.card I+(D-C*⅟A*B).rank := by
  let L : Matrix (I ⊕ U) (I ⊕ U) K := fromBlocks 1 0 (C*⅟A) 1
  let R : Matrix (I ⊕ V) (I ⊕ V) K := fromBlocks 1 (⅟A*B) 0 1
  let N := fromBlocks A (0 : Matrix I V K) (0 : Matrix U I K) (D-C*⅟A*B)
  have hL : L.det ≠ 0 := by
    dsimp [L]
    rw [det_fromBlocks_zero₁₂,det_one,det_one,one_mul]
    exact one_ne_zero
  have hR : R.det ≠ 0 := by
    dsimp [R]
    rw [det_fromBlocks_zero₂₁,det_one,det_one,one_mul]
    exact one_ne_zero
  have H : fromBlocks A B C D=L*N*R :=
    fromBlocks_eq_of_invertible₁₁ A B C D
  rw [H,rank_mul_eq_left_of_det_ne_zero R _ hR,
    rank_mul_eq_right_of_det_ne_zero L _ hL]
  change (fromBlocks A (0 : Matrix I V K) (0 : Matrix U I K) (D-C*⅟A*B)).rank=_
  rw [diagonal_rank,rank_of_isUnit A (isUnit_of_invertible A)]

#print axioms diagonal_rank
#print axioms upper_rank_ge
#print axioms schur_rank

end ResearchVerification.Friedland.SchurRank
