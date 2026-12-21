import ThirdG7ActualStackedPivot1703

namespace RectangularH3.ThirdG9
open Matrix Module
variable {K I A B : Type*} [Field K] [Fintype I] [Fintype A] [Fintype B]
  [DecidableEq I]

/-- From the entire literal old left- and right-centre rosters, choose all
three pivots. In particular no invertibility or onto condition for the
stacked chart is an input. The selected prior annihilator equations have
exactly the same original zero locus as the complete prior roster. -/
theorem g7_original_centre_step_input (U : Matrix I A K) (V : Matrix B I K)
    (hVU : V * U = 0) :
    ∃ (u : Fin U.rank ↪ I) (v : Fin U.rank ↪ A)
      (s : Fin V.rank ↪ B) (t : Fin V.rank ↪ I),
      (U.submatrix u v).det ≠ 0 ∧ (V.submatrix s t).det ≠ 0 ∧
      Set.range (U.submatrix id v).mulVec = Set.range U.mulVec ∧
      (∀ x : I → K, (V.submatrix s id) *ᵥ x = 0 ↔ V *ᵥ x = 0) ∧
      ∃ (rr : Fin (U.rank + V.rank) → Fin U.rank ⊕ Fin V.rank)
        (cc : Fin (U.rank + V.rank) ↪ I),
        Function.Injective rr ∧
        ((g7StackRows (V.submatrix s id) u).submatrix rr cc).det ≠ 0 ∧
        Nonempty ({x : I → K // V *ᵥ x = 0 ∧ x ∘ u = 0} ≃
          ({j // j ∉ Set.range cc} → K)) := by
  classical
  obtain ⟨u,v,hu,hv,hU⟩ := actual_rank_pivot_exists U
  obtain ⟨s,t,hs,ht,hV⟩ := actual_rank_pivot_exists V
  let U' := U.submatrix id v
  let V' := V.submatrix s id
  have hp : (U'.submatrix u id).det ≠ 0 := hU
  have h0 : V' * U' = 0 := by
    ext i j
    change (V * U) (s i) (v j) = 0
    rw [hVU]
    rfl
  have hspan : Set.range U'.mulVec = Set.range U.mulVec := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      let w : A → K := fun a => if h : ∃ j, v j = a then z h.choose else 0
      have hW : w ∘ v = z := by
        funext j
        change (if h : ∃ i, v i = v j then z h.choose else 0) = z j
        rw [dif_pos (show ∃ i, v i = v j from ⟨j,rfl⟩)]
        congr 1
        exact hv (Exists.choose_spec (show ∃ i, v i = v j from ⟨j,rfl⟩))
      refine ⟨w,?_⟩
      funext i
      change (∑ a, U i a * w a) = ∑ j, U i (v j) * z j
      calc
        _ = ∑ a ∈ Finset.univ.image v, U i a * w a := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro a _ ha
          have hN : ¬∃ j, v j = a :=
            fun ⟨j,hj⟩ => ha (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩)
          simp [w,hN]
        _ = _ := by
          rw [Finset.sum_image (fun a _ b _ h => hv h)]
          exact Finset.sum_congr rfl fun j _ => congrArg (U i (v j) * ·) (congrFun hW j)
    · rintro ⟨z,rfl⟩
      refine ⟨(U.submatrix u v)⁻¹ *ᵥ (U.submatrix u id *ᵥ z),?_⟩
      rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec, Matrix.mul_assoc]
      exact congrArg (fun M : Matrix I A K => M *ᵥ z)
        (actual_rank_pivot_reconstruct U u v (Fintype.card_fin _).symm hU).symm
  have hVR : V'.rank = Fintype.card (Fin V.rank) := by
    have hminor : (V'.submatrix id t).det ≠ 0 := hV
    apply le_antisymm V'.rank_le_card_height
    rw [← Matrix.rank_of_det_ne_zero hminor]
    exact V'.rank_submatrix_le id t
  have honto : Function.Surjective V'.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, Module.finrank_pi]
    exact hVR
  have heq (x : I → K) : V' *ᵥ x = 0 ↔ V *ᵥ x = 0 := by
    constructor
    · intro hh
      rw [actual_rank_pivot_reconstruct V s t (Fintype.card_fin _).symm hV,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hh]
      simp
    · intro hh
      funext j
      exact congrFun hh (s j)
  obtain ⟨rr,cc,hrr,hdet,⟨e⟩⟩ := g7_actual_stacked_pivot V' U' u hp h0 honto
  let f : Fin (U.rank + V.rank) ≃ Fin (Fintype.card (Fin U.rank) + Fintype.card (Fin V.rank)) :=
    finCongr (by simp)
  let c : Fin (U.rank+V.rank) ↪ I := f.toEmbedding.trans cc
  have hcRange : Set.range c = Set.range cc := by
    ext j
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨f i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨f.symm i,by simp [c, Function.Embedding.trans]⟩
  have hstack (x : I → K) : g7StackRows V' u *ᵥ x = 0 ↔ V *ᵥ x = 0 ∧ x ∘ u = 0 := by
    rw [g7_stack_rows_read]
    constructor
    · intro h
      exact ⟨(heq x).mp (funext fun j => congrFun h (.inr j)),
        funext fun j => congrFun h (.inl j)⟩
    · rintro ⟨hVx,hUx⟩
      have h' := (heq x).mpr hVx
      rw [h',hUx]
      funext j
      cases j <;> rfl
  have hdet' : ((g7StackRows V' u).submatrix (rr ∘ f) c).det ≠ 0 := by
    change (((g7StackRows V' u).submatrix rr cc).submatrix f f).det ≠ 0
    rw [Matrix.det_submatrix_equiv_self]
    exact hdet
  let e0 : {x : I → K // V *ᵥ x = 0 ∧ x ∘ u = 0} ≃
      {x // g7StackRows V' u *ᵥ x = 0} :=
    Equiv.subtypeEquivRight (fun x => (hstack x).symm)
  refine ⟨⟨u,hu⟩,⟨v,hv⟩,⟨s,hs⟩,⟨t,ht⟩,hU,hV,hspan,heq,
    rr ∘ f,c,hrr.comp f.injective,hdet',⟨?_⟩⟩
  change _ ≃ ({j // j ∉ Set.range c} → K)
  rw [hcRange]
  exact e0.trans e

#print axioms g7_original_centre_step_input
end RectangularH3.ThirdG9
