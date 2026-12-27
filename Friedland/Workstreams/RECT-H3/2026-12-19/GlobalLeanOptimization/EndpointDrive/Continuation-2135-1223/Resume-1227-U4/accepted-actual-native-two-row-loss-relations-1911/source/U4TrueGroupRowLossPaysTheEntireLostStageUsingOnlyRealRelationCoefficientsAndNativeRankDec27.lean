import U4EveryActualLinearPreimageInOneNativeCoefficientFieldHasOnlyItsTrueNullityManyFreeParametersDec27
namespace RectangularH3.PaperPencil
open Matrix IntermediateField
open scoped BigOperators Classical
noncomputable section
/-- One actual early-row relation under a known contraction. The only
additional RHS parameters are the real relation coefficients; the
remaining vector coordinates cost the native nullity. -/
theorem v24_known_contraction_and_one_genuine_prior_row_relation_save_the_required_native_coordinates_dec27
    {K E : Type}[Field K][Field E][Algebra K E] {B C m cost p : ℕ}
    (P : Finset E) (A : Matrix (Fin C) (Fin B) E)
    (prev : Fin m→Fin C→E) (v : Fin B→E) (coef : Fin m→E)
    (amem : ∀ i j,A i j∈IntermediateField.adjoin K (P:Set E))
    (pmem : ∀ i j,prev i j∈IntermediateField.adjoin K (P:Set E))
    (actual : A.mulVec v=(fun i=>∑ j:Fin m,coef j*prev j i))
    (lower : p≤A.rank) (budget : m+cost≤p) :
    ∃ Q:Finset E,Q.card≤B-cost ∧
      ∀ i,v i∈IntermediateField.adjoin K ((P∪Q:Finset E):Set E) := by
  classical
  let R : Finset E := Finset.univ.image coef
  have rcard:R.card≤m:=by
    simpa [R] using (Finset.card_image_le (s:=Finset.univ) (f:=coef))
  let P' := P∪R
  let F := IntermediateField.adjoin K (P':Set E)
  have incl:IntermediateField.adjoin K (P:Set E)≤F:=
    IntermediateField.adjoin.mono _ _ _ (fun _ h=>Finset.mem_union_left _ h)
  have cmem (i:Fin m):coef i∈F:=IntermediateField.subset_adjoin K _ <|
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have rhs (i:Fin C):(∑ j:Fin m,coef j*prev j i)∈F:=
    F.sum_mem (fun j _=>F.mul_mem (cmem j) (incl (pmem j i)))
  obtain ⟨Q,qcard,qmem⟩:=v24_true_matrix_equation_reconstructs_every_actual_solution_from_only_nullity_many_new_parameters_dec27
    P' A v _ actual (fun i j=>incl (amem i j)) rhs
  refine ⟨R∪Q,?_,?_⟩
  · have c := Finset.card_union_le R Q
    have rk:A.rank≤B:=by simpa only [Fintype.card_fin] using A.rank_le_card_width
    omega
  · intro i
    simpa only [P',Finset.union_assoc] using qmem i

/-- The other case: the actual owner-diagonal relation gives a nonzero
first-direction combination, normalized to one specified entry.
Exactly e−1 extra parameter values cover that combination. This yields
the same genuine preimage argument without any delta-specific chart. -/
theorem v24_normalized_actual_diagonal_contraction_and_one_original_prior_row_relation_pay_a_whole_bad_stage_dec27
    {K E : Type}[Field K][Field E][Algebra K E] {B C m e cost p : ℕ}
    (P : Finset E) (F : Fin e→Matrix (Fin C) (Fin B) E)
    (prev : Fin m→Fin C→E) (v : Fin B→E) (coef : Fin m→E)
    (xi : Fin e→E) (j0 : Fin e) (norm : xi j0=1)
    (fmem : ∀ t i j,F t i j∈IntermediateField.adjoin K (P:Set E))
    (pmem : ∀ i j,prev i j∈IntermediateField.adjoin K (P:Set E))
    (actual : Matrix.mulVec ((fun i j=>∑ t:Fin e,xi t*F t i j) : Matrix (Fin C) (Fin B) E) v
      =(fun i=>∑ j:Fin m,coef j*prev j i))
    (lower : p≤Matrix.rank ((fun i j=>∑ t:Fin e,xi t*F t i j) : Matrix (Fin C) (Fin B) E))
    (budget : (e-1)+m+cost≤p) :
    ∃ Q:Finset E,Q.card≤B-cost ∧
      ∀ i,v i∈IntermediateField.adjoin K ((P∪Q:Finset E):Set E) := by
  classical
  let R : Finset E := (Finset.univ.erase j0).image xi
  have rcard:R.card≤e-1:=by
    have h:=Finset.card_image_le (s:=Finset.univ.erase j0) (f:=xi)
    simpa only [R,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] using h
  let P' := P∪R
  let S := IntermediateField.adjoin K (P':Set E)
  have incl:IntermediateField.adjoin K (P:Set E)≤S:=
    IntermediateField.adjoin.mono _ _ _ (fun _ h=>Finset.mem_union_left _ h)
  have xmem (i:Fin e):xi i∈S:=by
    by_cases h:i=j0
    · rw [h,norm];exact S.one_mem
    · exact IntermediateField.subset_adjoin K _ <|
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩,rfl⟩)
  let A : Matrix (Fin C) (Fin B) E := fun i j=>∑ t:Fin e,xi t*F t i j
  have amem (i:Fin C) (j:Fin B):A i j∈S:=S.sum_mem (fun t _=>S.mul_mem (xmem t) (incl (fmem t i j)))
  obtain ⟨Q,qcard,qmem⟩:=
    v24_known_contraction_and_one_genuine_prior_row_relation_save_the_required_native_coordinates_dec27
      (cost:=(e-1)+cost) (p:=p) P' A prev v coef amem (fun i j=>incl (pmem i j)) actual lower (by omega)
  refine ⟨R∪Q,?_,?_⟩
  · have c:=Finset.card_union_le R Q
    have rk:A.rank≤B:=by simpa only [Fintype.card_fin] using A.rank_le_card_width
    have lo:p≤A.rank:=lower
    have pB:p≤B:=lo.trans rk
    have bcost:(e-1)+cost≤B:=by omega
    calc (R∪Q).card≤R.card+Q.card:=c
      _≤(e-1)+(B-((e-1)+cost)):=Nat.add_le_add rcard qcard
      _=B-cost:=by omega
  · intro i
    simpa only [P',Finset.union_assoc] using qmem i

#print axioms v24_known_contraction_and_one_genuine_prior_row_relation_save_the_required_native_coordinates_dec27
#print axioms v24_normalized_actual_diagonal_contraction_and_one_original_prior_row_relation_pay_a_whole_bad_stage_dec27
end
end RectangularH3.PaperPencil
