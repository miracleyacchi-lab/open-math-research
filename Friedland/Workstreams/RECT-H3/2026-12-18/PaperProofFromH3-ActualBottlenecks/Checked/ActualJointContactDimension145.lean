import ActualJointMaxima144

namespace RectangularH3.FortyEight.Mixed
open Matrix Module MvPolynomial Submodule
noncomputable section
variable {r a b c m : ℕ}

/-- A single polynomial roster of all genuine local contacts yields a
constant generic dimension of their common span. The span in question
is the actual S, not a freely variable contact subspace. -/
theorem actualJointContactDimension145 (T : ConormalWord133 r a b c) (j : Fin a)
    (hT : ∀ z g, eval (z ∘ markAction a b c g) ∘ T = eval z ∘ T)
    (hR : Contact.Generic (fun z : Marks r a b c → ℂ =>
      LinearIndependent ℂ (fun i => radial (xAt z i) (yAt z i))))
    (hD : Contact.Generic (fun z => ∀ i, finrank ℂ (ProjectedContact133 z (eval z ∘ T) i) = m)) :
    ∃ H, Contact.Generic (fun z =>
      finrank ℂ (jointProjectedContact133 z (eval z ∘ T)) = H) := by
  classical
  choose V _ hV using (fun i : Fin r => actualOwnerSections142 T hT j i hR
    (hD.mono (fun _ h => (h i).ge)))
  let W (u : Fin r × Fin m) (q : Fin b) (p : Fin a) :=
    trueLiftWord141 (fun _ => u.1) (V u.1) u.2 q p
  let A : Matrix (Fin b × Fin a) (Fin r ⊕ (Fin r × Fin m)) (MvPolynomial (Marks r a b c) ℂ) :=
    fun (q,p) => Sum.elim (fun i => polyRadial134 i q p) (fun u => W u q p)
  let G (z : Marks r a b c → ℂ) : Fin r ⊕ (Fin r × Fin m) → PairSpace a b :=
    Sum.elim (fun i => radial (xAt z i) (yAt z i)) (fun u q p => eval z (W u q p))
  have hcol (z : Marks r a b c → ℂ) :
      (A.map (eval z)).col = fun i (q,p) => G z i q p := by
    funext i d
    obtain ⟨q,p⟩ := d
    cases i with
    | inl i =>
      change eval z (polyRadial134 i q p) = radial (xAt z i) (yAt z i) q p
      simp [polyRadial134,radial,xAt,yAt]
    | inr i => rfl
  let P (z : Marks r a b c → ℂ) := span ℂ (Set.range (G z))
  have hdim (z : Marks r a b c → ℂ) : finrank ℂ (P z) = (A.map (eval z)).rank := by
    let E : PairSpace a b ≃ₗ[ℂ] (Fin b × Fin a → ℂ) :=
      { toFun := fun v (q,p) => v q p
        invFun := fun v q p => v (q,p)
        left_inv := fun _ => rfl
        right_inv := fun v => funext (fun ⟨q,p⟩ => rfl)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hP : (P z).map E.toLinearMap = span ℂ (Set.range (A.map (eval z)).col) := by
      change (span ℂ (Set.range (G z))).map E.toLinearMap = _
      rw [map_span,← Set.range_comp,hcol]
      rfl
    rw [Matrix.rank_eq_finrank_span_cols,← hP]
    exact (Submodule.equivMapOfInjective E.toLinearMap E.injective (P z)).finrank_eq
  have hRle (z : Marks r a b c → ℂ) : allRadials z ≤ P z := by
    apply span_le.mpr
    rintro w ⟨i,rfl⟩
    exact subset_span ⟨.inl i,rfl⟩
  have hlocal (z : Marks r a b c → ℂ)
      (hz : ∀ i, (∀ l, (fun q => eval z (V i l (.inl q))) ∈ radical z (eval z ∘ T) i) ∧
        LinearIndependent ℂ (fun l => (allRadials z).mkQ
          (mixedLiftValue139 (trueLiftWord141 (fun _ => i) (V i)) z l)))
      (hd : ∀ i, finrank ℂ (ProjectedContact133 z (eval z ∘ T) i) = m)
      (i : Fin r) :
      span ℂ (Set.range (fun l : Fin m => (allRadials z).mkQ (G z (.inr (i,l))))) =
      ProjectedContact133 z (eval z ∘ T) i := by
    have he (l : Fin m) : G z (.inr (i,l)) =
        pairLift (xAt z i) (yAt z i) (splitPair a b (fun q => eval z (V i l (.inl q)))) :=
      trueLiftWord_eval141 (fun _ => i) (V i) z l
    apply eq_of_le_of_finrank_le
    · apply span_le.mpr
      rintro v ⟨l,rfl⟩
      change (allRadials z).mkQ (G z (.inr (i,l))) ∈ _
      rw [he]
      exact Submodule.mem_map.mpr ⟨_,(hz i).1 l,rfl⟩
    · change finrank ℂ (ProjectedContact133 z (eval z ∘ T) i) ≤
          finrank ℂ (span ℂ (Set.range (fun l : Fin m => (allRadials z).mkQ
            (mixedLiftValue139 (trueLiftWord141 (fun _ => i) (V i)) z l))))
      rw [hd,finrank_span_eq_card (hz i).2,Fintype.card_fin]
  have hS (z : Marks r a b c → ℂ)
      (hz : ∀ i, (∀ l, (fun q => eval z (V i l (.inl q))) ∈ radical z (eval z ∘ T) i) ∧
        LinearIndependent ℂ (fun l => (allRadials z).mkQ
          (mixedLiftValue139 (trueLiftWord141 (fun _ => i) (V i)) z l)))
      (hd : ∀ i, finrank ℂ (ProjectedContact133 z (eval z ∘ T) i) = m) :
      (P z).map (allRadials z).mkQ = jointProjectedContact133 z (eval z ∘ T) := by
    change (span ℂ (Set.range (G z))).map (allRadials z).mkQ = _
    rw [map_span,← Set.range_comp]
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨i|⟨i,l⟩,rfl⟩
      · have he : (allRadials z).mkQ (G z (.inl i)) = 0 :=
          (Quotient.mk_eq_zero _).mpr (subset_span (Set.mem_range_self i))
        change (allRadials z).mkQ (G z (.inl i)) ∈ _
        rw [he]
        exact zero_mem _
      · apply le_iSup (ProjectedContact133 z (eval z ∘ T)) i
        rw [← hlocal z hz hd i]
        exact subset_span (Set.mem_range_self l)
    · apply iSup_le
      intro i
      rw [← hlocal z hz hd i]
      apply span_le.mpr
      rintro _ ⟨l,rfl⟩
      exact subset_span (Set.mem_range_self (Sum.inr (i,l) : Fin r ⊕ (Fin r × Fin m)))
  obtain ⟨w,hw⟩ := (max_rank28 A).nonempty
  refine ⟨(A.map (eval w)).rank-r,?_⟩
  apply ((((Contact.generic_forall hV).and hD).and hR).and (Gale.generic_rank_ge A w)).mono
  rintro z ⟨⟨⟨hz,hd⟩,hr⟩,hmax⟩
  have h := (((allRadials z).mkQ).domRestrict (P z)).finrank_range_add_finrank_ker
  have hRdim : finrank ℂ (allRadials z) = r := by
    change finrank ℂ (span ℂ (Set.range (fun l => radial (xAt z l) (yAt z l)))) = r
    rw [finrank_span_eq_card hr,Fintype.card_fin]
  rw [LinearMap.range_domRestrict,hS z hz hd,LinearMap.ker_domRestrict,ker_mkQ,
    ← (P z).finrank_map_subtype_eq,Submodule.map_comap_subtype,inf_of_le_right (hRle z),
    hRdim,hdim] at h
  have hm := hw z
  change (A.map (eval z)).rank ≤ (A.map (eval w)).rank at hm
  change (A.map (eval w)).rank ≤ (A.map (eval z)).rank at hmax
  omega

#print axioms actualJointContactDimension145
end
end RectangularH3.FortyEight.Mixed
