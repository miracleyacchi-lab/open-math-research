import X2FiniteVectorRado0134
import X2ExactCounts0113

namespace RectangularH3.X1
open Module
open scoped BigOperators

/-- The X.1 envelope supplies the X.2 independent representatives in the
actual quotient by the very same H0. Representatives are lifted in their
original subspaces. With exactly δ labels they span modulo H0; otherwise
the additional original columns have not been supplied. -/
theorem x2_original_representatives_of_profile0134
    {𝕜 V I J : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] [Fintype I] [DecidableEq I] [DecidableEq J]
    (H0 : Submodule 𝕜 V) (A : J → Submodule 𝕜 V)
    (owner : J → I) (p : I → ℕ) (f : (I → ℕ) → ℤ) (selected : Finset J)
    (hcard : selected.card ≤ finrank 𝕜 (V ⧸ H0))
    (hcap : ∀ i, ownerCounts0113 owner selected i ≤ p i)
    (hprofile : ∀ s, s ⊆ selected →
      (finrank 𝕜 ↑(s.sup (fun j => (A j).map H0.mkQ)) : ℤ) =
        f (ownerCounts0113 owner s))
    (henv : ∀ x, (∀ i, x i ≤ p i) →
      min (finrank 𝕜 (V ⧸ H0) : ℤ) (∑ i : I, (x i : ℤ)) ≤ f x) :
    ∃ x : selected → V, (∀ j : selected, x j ∈ A j) ∧
      LinearIndependent 𝕜 (H0.mkQ ∘ x) ∧
      (selected.card = finrank 𝕜 (V ⧸ H0) →
        H0 ⊔ Submodule.span 𝕜 (Set.range x) = ⊤) := by
  have hd := actual_selected_hall_rank0113 owner p (finrank 𝕜 (V ⧸ H0)) f
    (fun s => finrank 𝕜 ↑(s.sup (fun j => (A j).map H0.mkQ))) selected
    hcard hcap hprofile henv
  obtain ⟨v,hv,hvm⟩ :=
    finite_vector_rado0134 (fun j => (A j).map H0.mkQ) selected hd
  have hl (j : selected) : ∃ u : V, u ∈ A j ∧ H0.mkQ u = v j :=
    Submodule.mem_map.mp (hvm j)
  let x (j : selected) : V := Classical.choose (hl j)
  have hm (j : selected) : x j ∈ A j := (Classical.choose_spec (hl j)).1
  have hq (j : selected) : H0.mkQ (x j) = v j := (Classical.choose_spec (hl j)).2
  have he : H0.mkQ ∘ x = v := funext hq
  refine ⟨x,hm,by rw [he]; exact hv,?_⟩
  intro hs
  apply (Submodule.map_mkQ_eq_top H0 _).mp
  rw [Submodule.map_span, ← Set.range_comp, he]
  exact hv.span_eq_top_of_card_eq_finrank' (by simpa using hs)

/-- When each basic slot really is the range of its original free-third
linear map, choose actual preimages on those original labels. -/
theorem x2_original_free_third_values0134
    {𝕜 V D I J : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [AddCommGroup D] [Module 𝕜 D] [FiniteDimensional 𝕜 V]
    [Fintype I] [DecidableEq I] [DecidableEq J]
    (H0 : Submodule 𝕜 V) (column : J → D →ₗ[𝕜] V)
    (owner : J → I) (p : I → ℕ) (f : (I → ℕ) → ℤ) (selected : Finset J)
    (hcard : selected.card ≤ finrank 𝕜 (V ⧸ H0))
    (hcap : ∀ i, ownerCounts0113 owner selected i ≤ p i)
    (hprofile : ∀ s, s ⊆ selected →
      (finrank 𝕜 ↑(s.sup (fun j => ((column j).range).map H0.mkQ)) : ℤ) =
        f (ownerCounts0113 owner s))
    (henv : ∀ x, (∀ i, x i ≤ p i) →
      min (finrank 𝕜 (V ⧸ H0) : ℤ) (∑ i : I, (x i : ℤ)) ≤ f x) :
    ∃ z : selected → D,
      LinearIndependent 𝕜 (H0.mkQ ∘ fun j : selected => column j (z j)) ∧
      (selected.card = finrank 𝕜 (V ⧸ H0) →
        H0 ⊔ Submodule.span 𝕜
          (Set.range (fun j : selected => column j (z j))) = ⊤) := by
  obtain ⟨x,hx,hli,hfull⟩ := x2_original_representatives_of_profile0134
    H0 (fun j => (column j).range) owner p f selected hcard hcap hprofile henv
  let z (j : selected) : D := Classical.choose (hx j)
  have he : (fun j : selected => column j (z j)) = x :=
    funext fun j => Classical.choose_spec (hx j)
  refine ⟨z,?_,?_⟩
  · rw [he]; exact hli
  · rw [he]; exact hfull

/-- If enough original basic labels exist, select exactly δ without
relabeling, and then obtain actual free-third values spanning modulo H0. -/
theorem x2_saturating_original_subset0134
    {𝕜 V D I J : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [AddCommGroup D] [Module 𝕜 D] [FiniteDimensional 𝕜 V]
    [Fintype I] [DecidableEq I] [DecidableEq J]
    (H0 : Submodule 𝕜 V) (column : J → D →ₗ[𝕜] V)
    (owner : J → I) (p : I → ℕ) (f : (I → ℕ) → ℤ) (roster : Finset J)
    (henough : finrank 𝕜 (V ⧸ H0) ≤ roster.card)
    (hcap : ∀ i, ownerCounts0113 owner roster i ≤ p i)
    (hprofile : ∀ s, s ⊆ roster →
      (finrank 𝕜 ↑(s.sup (fun j => ((column j).range).map H0.mkQ)) : ℤ) =
        f (ownerCounts0113 owner s))
    (henv : ∀ x, (∀ i, x i ≤ p i) →
      min (finrank 𝕜 (V ⧸ H0) : ℤ) (∑ i : I, (x i : ℤ)) ≤ f x) :
    ∃ selected : Finset J, selected ⊆ roster ∧
      selected.card = finrank 𝕜 (V ⧸ H0) ∧
      ∃ z : selected → D,
        LinearIndependent 𝕜 (H0.mkQ ∘ fun j : selected => column j (z j)) ∧
        H0 ⊔ Submodule.span 𝕜
          (Set.range (fun j : selected => column j (z j))) = ⊤ := by
  obtain ⟨s,hs,hδ⟩ := Finset.exists_subset_card_eq henough
  have hcs (i : I) : ownerCounts0113 owner s i ≤ p i :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hs)).trans (hcap i)
  obtain ⟨z,hz,hzspan⟩ := x2_original_free_third_values0134
    H0 column owner p f s hδ.le hcs (fun t ht => hprofile t (ht.trans hs)) henv
  exact ⟨s,hs,hδ,z,hz,hzspan hδ⟩

end RectangularH3.X1
#print axioms RectangularH3.X1.x2_original_representatives_of_profile0134
#print axioms RectangularH3.X1.x2_original_free_third_values0134
#print axioms RectangularH3.X1.x2_saturating_original_subset0134
