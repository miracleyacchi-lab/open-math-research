import CoreFanContactCommon292

namespace RectangularH3.FortyEight.SmallWide
open Module LinearMap RectangularH3.Contact

theorem fan_contact_choose_basis_labels292
    {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (F : I → V) (hS : Submodule.span K (Set.range F) = ⊤) :
    ∃ g : Fin (finrank K V) → I, Function.Injective g ∧
      Submodule.span K (Set.range (F ∘ g)) = ⊤ := by
  have h := Submodule.exists_fun_fin_finrank_span_eq K (Set.range F)
  rw [hS, finrank_top] at h
  obtain ⟨v,hm,hs,hi⟩ := h
  choose g hg using hm
  have hv : F ∘ g = v := funext hg
  exact ⟨g, fun a b hab => hi.injective (by rw [← hg a, ← hg b,hab]), hv ▸ hs⟩

theorem fan_contact_choose_spanning_labels292
    {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (J : I → Submodule K V) (hS : (⨆ i, J i) = ⊤) :
    ∃ B : Finset I, B.card ≤ finrank K V ∧ (⨆ i : B, J i.val) = ⊤ := by
  classical
  let X : Set V := {v | ∃ i, v ∈ J i}
  have htop : Submodule.span K X = ⊤ := by
    apply top_unique
    rw [← hS]
    exact iSup_le (fun i v hv => Submodule.subset_span ⟨i,hv⟩)
  have h := Submodule.exists_fun_fin_finrank_span_eq K X
  rw [htop, finrank_top] at h
  obtain ⟨v,hm,hs,_⟩ := h
  have hm' : ∀ a, ∃ i : I, v a ∈ J i := hm
  choose j hj using hm'
  let B := Finset.univ.image j
  refine ⟨B,(Finset.card_image_le (s := Finset.univ)).trans_eq (by simp),top_unique ?_⟩
  rw [← hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  have ha : j a ∈ B := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  exact (le_iSup (fun i : B => J i.val) ⟨j a,ha⟩) (hj a)

theorem fan_contact_permute_marked_label292
    {I J : Type*} [Finite I]
    (f g : I → J) (hf : Function.Injective f) (hg : Function.Injective g) (j k : J)
    (hfJ : ∀ i, f i ≠ j) (hgJ : ∀ i, g i ≠ k) :
    ∃ π : Equiv.Perm J, π j = k ∧ ∀ i, π (f i) = g i := by
  let F : Option I → J := fun i => i.elim j f
  let G : Option I → J := fun i => i.elim k g
  have hF : Function.Injective F := by
    intro i i' h
    cases i with
    | none => cases i' with
      | none => rfl
      | some b => exact (hfJ b h.symm).elim
    | some a => cases i' with
      | none => exact (hfJ a h).elim
      | some b => exact congrArg some (hf h)
  have hG : Function.Injective G := by
    intro i i' h
    cases i with
    | none => cases i' with
      | none => rfl
      | some b => exact (hgJ b h.symm).elim
    | some a => cases i' with
      | none => exact (hgJ a h).elim
      | some b => exact congrArg some (hg h)
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair F G hF hG
  exact ⟨π,hπ none,fun i => hπ (some i)⟩

theorem fan_contact_generic_relabel292
    {K σ : Type*} [Field K] {P : (σ → K) → Prop}
    (h : Generic P) (π : Equiv.Perm σ) : Generic (fun x => P (x ∘ π)) := by
  obtain ⟨D,hD,hgood⟩ := h
  refine ⟨MvPolynomial.rename π D, ?_, fun x hx => hgood _ ?_⟩
  · intro h
    apply hD
    apply MvPolynomial.rename_injective π π.injective
    simpa using h
  · simpa [MvPolynomial.eval_rename] using hx

theorem fan_contact_generic_all_outside_quotients292
    {K σ I J : Type*} [Field K] [Finite I] [Fintype J]
    (P : (I → J) → J → (σ → K) → Prop)
    (ρ : Equiv.Perm J → Equiv.Perm σ)
    (equiv : ∀ π f j x, P f j (x ∘ ρ π) → P (π ∘ f) (π j) x)
    (f g : I → J) (hf : Function.Injective f) (hg : Function.Injective g)
    (j : J) (hfJ : ∀ i, f i ≠ j) (hSeed : Generic (P f j)) :
    Generic (fun x => ∀ k : {k // k ∉ Set.range g}, P g k.val x) := by
  classical
  apply generic_forall
  intro k
  have hk (i : I) : g i ≠ k.val := fun hi => k.property ⟨i,hi⟩
  obtain ⟨π,hπj,hπf⟩ := fan_contact_permute_marked_label292 f g hf hg j k.val hfJ hk
  have hπg : π ∘ f = g := funext hπf
  apply (fan_contact_generic_relabel292 hSeed (ρ π)).mono
  intro x hx
  simpa only [hπg, hπj] using equiv π f j x hx

theorem fan_contact_generic_spanning_block292
    {K σ J : Type*} [Field K] (P : Finset J → (σ → K) → Prop)
    (ρ : Equiv.Perm J → Equiv.Perm σ)
    (equiv : ∀ π B x, P B (x ∘ ρ π) → P (B.map π.toEmbedding) x)
    (A B : Finset J) (hcard : A.card = B.card) (hSeed : Generic (P A)) :
    Generic (P B) := by
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_map_finset_eq A B hcard
  apply (fan_contact_generic_relabel292 hSeed (ρ π)).mono
  intro x hx
  simpa only [hπ] using equiv π A x hx

theorem fan_contact_common_finite_open292
    {K σ T : Type*} [Field K] [Infinite K] [Fintype T]
    (actual : (σ → K) → Prop) (P : T → (σ → K) → Prop)
    (ha : Generic actual) (hs : ∀ t, Generic (P t)) :
    ∃ x, actual x ∧ ∀ t, P t x := (ha.and (generic_forall hs)).nonempty

#print axioms fan_contact_choose_basis_labels292
#print axioms fan_contact_choose_spanning_labels292
#print axioms fan_contact_permute_marked_label292
#print axioms fan_contact_generic_relabel292
#print axioms fan_contact_generic_all_outside_quotients292
#print axioms fan_contact_generic_spanning_block292
#print axioms fan_contact_common_finite_open292
end RectangularH3.FortyEight.SmallWide
