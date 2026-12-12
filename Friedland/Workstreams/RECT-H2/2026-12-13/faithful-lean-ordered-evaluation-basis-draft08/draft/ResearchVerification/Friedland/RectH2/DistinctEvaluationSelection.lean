import Mathlib

/-! Canonical §2.1: once the evaluations away from any finite set
span the required space, select finitely many actual evaluations at
pairwise distinct nodes. No new construction of H₀ is involved. -/
namespace ResearchVerification.Friedland.RectH2.DistinctEvaluationSelection

open Module
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Span of the row vectors in a finite set of node-row pairs. -/
def selectedSpan (A : Finset (ℂ × V)) : Submodule ℂ V :=
  Submodule.span ℂ (Prod.snd '' (A : Set (ℂ × V)))

/-- One step of the paper's finite-exclusion basis selection. -/
theorem one_more (S : ℂ → Set V) (K W : Submodule ℂ V)
    (hspan : ∀ E : Set ℂ, E.Finite →
      Submodule.span ℂ {v : V | ∃ s ∉ E, v ∈ S s} = K)
    (hle : W ≤ K) (hne : W ≠ K) (E : Set ℂ) (hE : E.Finite) :
    ∃ s ∉ E, ∃ v ∈ S s, v ∉ W := by
  classical
  by_contra h
  have hle' : Submodule.span ℂ {v : V | ∃ s ∉ E, v ∈ S s} ≤ W := by
    apply Submodule.span_le.mpr
    rintro v ⟨s, hs, hv⟩
    by_contra hvW
    exact h ⟨s, hs, v, hv, hvW⟩
  rw [hspan E hE] at hle'
  exact hne (le_antisymm hle hle')

/-- Each new nonspan evaluation strictly increases the finite span.
The recursion is bounded by the remaining dimension. This supplies
finite distinct-node spanning; extraction of an ordered independent
basis and the exact stack kernel are separate downstream operations. -/
theorem finite_distinct_span (S : ℂ → Set V) (K : Submodule ℂ V)
    (hmem : ∀ s : ℂ, S s ⊆ K)
    (hspan : ∀ E : Set ℂ, E.Finite →
      Submodule.span ℂ {v : V | ∃ s ∉ E, v ∈ S s} = K)
    (E : Set ℂ) (hE : E.Finite) :
    ∃ A : Finset (ℂ × V),
      (∀ p ∈ A, p.1 ∉ E ∧ p.2 ∈ S p.1) ∧
      Set.InjOn Prod.fst (A : Set (ℂ × V)) ∧ selectedSpan A = K := by
  classical
  have bound : ∀ n : ℕ, ∀ A : Finset (ℂ × V),
      (∀ p ∈ A, p.1 ∉ E ∧ p.2 ∈ S p.1) →
      Set.InjOn Prod.fst (A : Set (ℂ × V)) →
      finrank ℂ K - finrank ℂ (selectedSpan A) ≤ n →
      ∃ B : Finset (ℂ × V),
        (∀ p ∈ B, p.1 ∉ E ∧ p.2 ∈ S p.1) ∧
        Set.InjOn Prod.fst (B : Set (ℂ × V)) ∧ selectedSpan B = K := by
    intro n
    induction n with
    | zero =>
      intro A hvalid huniq hb
      have hle : selectedSpan A ≤ K := by
        apply Submodule.span_le.mpr
        rintro _ ⟨p, hp, rfl⟩
        exact hmem p.1 (hvalid p hp).2
      exact ⟨A, hvalid, huniq, Submodule.eq_of_le_of_finrank_le hle (by omega)⟩
    | succ n ih =>
      intro A hvalid huniq hb
      have hle : selectedSpan A ≤ K := by
        apply Submodule.span_le.mpr
        rintro _ ⟨p, hp, rfl⟩
        exact hmem p.1 (hvalid p hp).2
      by_cases hdone : selectedSpan A = K
      · exact ⟨A, hvalid, huniq, hdone⟩
      · let E' := E ∪ (Prod.fst '' (A : Set (ℂ × V)))
        have hE' : E'.Finite := hE.union (A.finite_toSet.image Prod.fst)
        obtain ⟨s, hs, v, hv, hvW⟩ := one_more S K (selectedSpan A) hspan hle hdone E' hE'
        have hsE : s ∉ E := fun hsE => hs (Or.inl hsE)
        have hsA : s ∉ Prod.fst '' (A : Set (ℂ × V)) := fun hsA => hs (Or.inr hsA)
        let B := insert (s,v) A
        have hvalidB : ∀ p ∈ B, p.1 ∉ E ∧ p.2 ∈ S p.1 := by
          intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hpA
          · exact ⟨hsE,hv⟩
          · exact hvalid p hpA
        have huniqB : Set.InjOn Prod.fst (B : Set (ℂ × V)) := by
          intro p hp q hq heq
          change p ∈ B at hp
          change q ∈ B at hq
          rcases Finset.mem_insert.mp hp with rfl | hpA
          · rcases Finset.mem_insert.mp hq with rfl | hqA
            · rfl
            · exact (hsA ⟨q,hqA,heq.symm⟩).elim
          · rcases Finset.mem_insert.mp hq with rfl | hqA
            · exact (hsA ⟨p,hpA,heq⟩).elim
            · exact huniq hpA hqA heq
        have hleB : selectedSpan A ≤ selectedSpan B := by
          apply Submodule.span_mono
          rintro _ ⟨p,hp,rfl⟩
          exact ⟨p,Finset.mem_insert_of_mem hp,rfl⟩
        have hvB : v ∈ selectedSpan B := Submodule.subset_span
          ⟨(s,v),Finset.mem_insert_self _ _,rfl⟩
        have hrank : finrank ℂ (selectedSpan A) < finrank ℂ (selectedSpan B) := by
          by_contra hn
          have he := Submodule.eq_of_le_of_finrank_le hleB (by omega)
          exact hvW (he.symm ▸ hvB)
        exact ih B hvalidB huniqB (by omega)
  exact bound (finrank ℂ K) ∅ (by simp) (by simp) (by omega)

#print axioms one_more
#print axioms finite_distinct_span

/-- Canonical §2.1: extract exactly dim K independent rows, keeping
their original distinct nodes. The selected rows are not replaced by
arbitrary linear combinations. -/
theorem ordered_basis_of_selected (S : ℂ → Set V) (K : Submodule ℂ V)
    (hmem : ∀ s : ℂ, S s ⊆ K) (E : Set ℂ)
    (A : Finset (ℂ × V))
    (hvalid : ∀ p ∈ A, p.1 ∉ E ∧ p.2 ∈ S p.1)
    (huniq : Set.InjOn Prod.fst (A : Set (ℂ × V)))
    (hspan : selectedSpan A = K) :
    ∃ (s : Fin (finrank ℂ K) → ℂ)
      (B : Module.Basis (Fin (finrank ℂ K)) ℂ K),
      Function.Injective s ∧
      ∀ i, s i ∉ E ∧ (B i : V) ∈ S (s i) := by
  classical
  let R : Set K := {v | ∃ p ∈ A, p.2 = (v : V)}
  have himage : K.subtype '' R = Prod.snd '' (A : Set (ℂ × V)) := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨p,hp,he⟩ := hu
      exact ⟨p,hp,he⟩
    · rintro ⟨p,hp,rfl⟩
      have hpK : p.2 ∈ K := hmem p.1 (hvalid p hp).2
      exact ⟨⟨p.2,hpK⟩,⟨p,hp,rfl⟩,rfl⟩
  have hmap : (Submodule.span ℂ R).map K.subtype = K := by
    rw [Submodule.map_span,himage]
    exact hspan
  have htop : ⊤ ≤ Submodule.span ℂ R := by
    intro v _
    have hv : (v : V) ∈ (Submodule.span ℂ R).map K.subtype := by
      rw [hmap]
      exact v.property
    obtain ⟨u,hu,he⟩ := Submodule.mem_map.mp hv
    have huv : u = v := Subtype.ext he
    exact huv ▸ hu
  let J : Set K := (linearIndepOn_empty ℂ id).extend (Set.empty_subset R)
  let b : Module.Basis J ℂ K := Module.Basis.ofSpan htop
  letI : Fintype J := FiniteDimensional.fintypeBasisIndex b
  have hc : Fintype.card J = finrank ℂ K :=
    (Module.finrank_eq_card_basis b).symm
  let e : J ≃ Fin (finrank ℂ K) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hc])
  let B := b.reindex e
  have hBR (i : Fin (finrank ℂ K)) : B i ∈ R := by
    change b.reindex e i ∈ R
    rw [Module.Basis.reindex_apply]
    exact Module.Basis.ofSpan_subset htop ⟨e.symm i,rfl⟩
  have hchoose (i : Fin (finrank ℂ K)) :
      ∃ p ∈ A, p.2 = (B i : V) := hBR i
  choose p hp hrow using hchoose
  refine ⟨fun i => (p i).1,B,?_,?_⟩
  · intro i j hij
    have hpij : p i = p j := huniq (hp i) (hp j) hij
    apply B.injective
    apply Subtype.ext
    rw [← hrow i,← hrow j,hpij]
  · intro i
    refine ⟨(hvalid (p i) (hp i)).1,?_⟩
    rw [← hrow i]
    exact (hvalid (p i) (hp i)).2

/-- End-to-end finite-exclusion selection in the original ambient
annihilator. No cardinality or independence assumption on a chosen
family remains. The finite-exclusion span hypothesis is precisely
the preceding regularity/annihilator lemma of §2.1. -/
theorem ordered_basis_of_finite_exclusion (S : ℂ → Set V)
    (K : Submodule ℂ V) (hmem : ∀ s : ℂ, S s ⊆ K)
    (hspan : ∀ E : Set ℂ, E.Finite →
      Submodule.span ℂ {v : V | ∃ s ∉ E, v ∈ S s} = K)
    (E : Set ℂ) (hE : E.Finite) :
    ∃ (s : Fin (finrank ℂ K) → ℂ)
      (B : Module.Basis (Fin (finrank ℂ K)) ℂ K),
      Function.Injective s ∧
      ∀ i, s i ∉ E ∧ (B i : V) ∈ S (s i) := by
  obtain ⟨A,hvalid,huniq,hA⟩ := finite_distinct_span S K hmem hspan E hE
  exact ordered_basis_of_selected S K hmem E A hvalid huniq hA

#print axioms ordered_basis_of_selected
#print axioms ordered_basis_of_finite_exclusion

end ResearchVerification.Friedland.RectH2.DistinctEvaluationSelection
