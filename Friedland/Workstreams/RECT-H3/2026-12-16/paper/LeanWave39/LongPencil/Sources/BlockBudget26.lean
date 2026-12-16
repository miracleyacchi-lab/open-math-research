import TowerOmission26

/-! Exact cost of simultaneous algebraic dependence. All blocks may use
    the same arbitrary parameters, including parameters chosen after
    all marks. One cannot spend one coordinate of one block twice. -/
namespace RectangularH3.FortyEight
open Set Algebra AlgebraicIndependent MvPolynomial
variable {K E A I : Type*} [CommRing K] [Nontrivial K] [Field E] [Algebra K E] [FaithfulSMul K E]
  [Fintype I] [Fintype A]

theorem dependent_block_budget26 (D : Finset E) (x : I → A → E)
    (hx : AlgebraicIndependent K (fun u : I × A => x u.1 u.2))
    (h : ∀ i, ¬ AlgebraicIndependent (Algebra.adjoin K (D : Set E)) (x i)) :
    Fintype.card I ≤ D.card := by
  classical
  let M := AlgebraicIndependent.matroid K E
  let f : I × A → E := fun u => x u.1 u.2
  have hfi : Function.Injective f := hx.injective
  choose pick ho using fun i => omit_of_dependent26 (D : Set E) (x i)
    (fun a b hab => congrArg Prod.snd (hfi (show f (i,a) = f (i,b) from hab))) (h i)
  let omitted : Finset (I × A) := Finset.univ.image (fun i : I => (i,pick i))
  let kept := SDiff.sdiff Finset.univ omitted
  let U : Finset E := Finset.univ.image f
  let W : Finset E := D ∪ kept.image f
  have hu : (U : Set E) = range f := by simp [U]
  have hI : M.Indep (U : Set E) := by
    rw [hu,matroid_indep_iff]
    exact hx.coe_range
  have hw : (U : Set E) ⊆ M.closure (W : Set E) := by
    rw [hu]
    rintro _ ⟨⟨i,j⟩,rfl⟩
    by_cases hij : j = pick i
    · subst j
      apply M.closure_mono _ (ho i)
      rintro u (hd | ⟨a,ha,rfl⟩)
      · exact Finset.mem_union_left _ hd
      · apply Finset.mem_union_right
        change f (i,a) ∈ kept.image f
        apply Finset.mem_image_of_mem f
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        change (i,a) ∉ Finset.univ.image (fun t : I => (t,pick t))
        rintro hmem
        obtain ⟨t,_,ht⟩ := Finset.mem_image.mp hmem
        have hat : t = i := congrArg Prod.fst ht
        subst t
        exact ha ((congrArg Prod.snd ht).symm)
    · apply M.subset_closure (W : Set E) (by simp [M])
      apply Finset.mem_union_right
      apply Finset.mem_image_of_mem
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change (i,j) ∉ Finset.univ.image (fun t : I => (t,pick t))
      rintro hmem
      obtain ⟨t,_,ht⟩ := Finset.mem_image.mp hmem
      have hat : t = i := congrArg Prod.fst ht
      subst t
      exact hij ((congrArg Prod.snd ht).symm)
  have hle := (hI.encard_le_eRk_of_subset hw).trans_eq (M.eRk_closure_eq _)
  have hcard := hle.trans (M.eRk_le_encard (W : Set E))
  simp only [Set.encard_coe_eq_coe_finsetCard, 
    ENat.natCast_le_natCast] at hcard
  have hU : U.card = Fintype.card (I × A) := by simp [U,Finset.card_image_of_injective _ hfi]
  have hO : omitted.card = Fintype.card I := by
    simpa only [omitted, Finset.card_univ] using
      Finset.card_image_of_injective (Finset.univ : Finset I)
        (show Function.Injective (fun i : I => (i,pick i)) from fun _ _ h => congrArg Prod.fst h)
  have hK : kept.card = Fintype.card (I × A) - Fintype.card I := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,hO]
  have hsub : Fintype.card I ≤ Fintype.card (I × A) := by
    rw [← hO,← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  have hW : W.card ≤ D.card + kept.card :=
    (Finset.card_union_le D (kept.image f)).trans (Nat.add_le_add_left Finset.card_image_le _)
  change U.card ≤ W.card at hcard
  omega

#print axioms dependent_block_budget26
end RectangularH3.FortyEight
