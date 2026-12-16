import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The post-parity integral transport in SECOND_GAP §2, THIRD_GAP §2
and FOURTH_GAP. Units are lazy dependent Fin places, not a tensor matrix.
Parity-tree planning and actual tangent-row realization are separate. -/
namespace RectangularH3.EarlyTransport46
open scoped BigOperators
open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def neighbours (allowed : I → J → Prop) (s : Finset I) : Finset J := by
  classical
  exact s.biUnion fun i => Finset.univ.filter (allowed i)

noncomputable def forbidden (allowed : I → J → Prop) (j : J) : Finset I := by
  classical
  exact Finset.univ.filter fun i => ¬ allowed i j

omit [Fintype I] in
@[simp] theorem mem_neighbours {allowed : I → J → Prop} {S : Finset I} {j : J} :
    j∈neighbours allowed S ↔ ∃ i∈S, allowed i j := by
  classical
  simp [neighbours]

omit [Fintype J] in
@[simp] theorem mem_forbidden {allowed : I → J → Prop} {i : I} {j : J} :
    i∈forbidden allowed j ↔ ¬ allowed i j := by
  classical
  simp [forbidden]

theorem full_neighbours {allowed : I → J → Prop}
    (bad : ∀ j, (forbidden allowed j).card≤2)
    {S : Finset I} (large : 2<S.card) : neighbours allowed S=Finset.univ := by
  classical
  ext j
  simp only [mem_univ,iff_true,mem_neighbours]
  by_contra hn
  have incl : S⊆forbidden allowed j := by
    intro i hi
    exact mem_forbidden.mpr (fun h => hn ⟨i,hi,h⟩)
  exact Nat.not_le_of_gt large ((Finset.card_le_card incl).trans (bad j))

noncomputable def pairSet (i i' : I) : Finset I := by
  classical
  exact {i,i'}

theorem weighted_bound {allowed : I → J → Prop} (supply : I → ℕ) (demand : J → ℕ)
    (bad : ∀ j, (forbidden allowed j).card≤2)
    (total : (∑ i, supply i)=(∑ j, demand j))
    (single : ∀ i, supply i ≤ ∑ j ∈ neighbours allowed {i}, demand j)
    (pair : ∀ i i', i≠i' → supply i+supply i' ≤ ∑ j ∈ neighbours allowed (pairSet i i'), demand j)
    (S : Finset I) : (∑ i ∈ S, supply i) ≤ ∑ j ∈ neighbours allowed S, demand j := by
  classical
  by_cases h : S.card=0
  · rw [Finset.card_eq_zero.mp h]
    simp
  by_cases h' : S.card=1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h'
    simpa using single i
  by_cases h'' : S.card=2
  · obtain ⟨i,i',hne,rfl⟩ := Finset.card_eq_two.mp h''
    simpa [pairSet,hne] using pair i i' hne
  rw [full_neighbours bad (show 2<S.card by omega)]
  exact (Finset.sum_le_sum_of_subset (Finset.subset_univ S)).trans total.le

/-- Every matched unit belongs to its actual sender and its actual
permitted receiver; there are no extra nominal or unused units. -/
theorem weighted_match {allowed : I → J → Prop} (supply : I → ℕ) (demand : J → ℕ)
    (bad : ∀ j, (forbidden allowed j).card≤2)
    (total : (∑ i, supply i)=(∑ j, demand j))
    (single : ∀ i, supply i ≤ ∑ j ∈ neighbours allowed {i}, demand j)
    (pair : ∀ i i', i≠i' → supply i+supply i' ≤ ∑ j ∈ neighbours allowed (pairSet i i'), demand j) :
    ∃ e : (Σ i, Fin (supply i)) ≃ (Σ j, Fin (demand j)),
      ∀ u, allowed u.1 (e u).1 := by
  classical
  let src := Σ i, Fin (supply i)
  let dst := Σ j, Fin (demand j)
  let choices (u : src) : Finset dst :=
    Finset.univ.filter fun v => allowed u.1 v.1
  have hh (S : Finset src) : S.card≤(S.biUnion choices).card := by
    let A := S.image Sigma.fst
    have inc : S⊆A.sigma (fun _ => Finset.univ) := by
      intro u hu
      exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hu,Finset.mem_univ _⟩
    let supports : Finset dst := (neighbours allowed A).sigma (fun _ => Finset.univ)
    have dst_eq : S.biUnion choices=supports := by
      apply Finset.ext
      intro v
      constructor
      · intro hv
        obtain ⟨u,hu,hv⟩ := Finset.mem_biUnion.mp hv
        change v ∈ Finset.univ.filter (fun v : dst => allowed u.1 v.1) at hv
        have h := (Finset.mem_filter.mp hv).2
        show v ∈ (neighbours allowed A).sigma (fun _ => Finset.univ)
        exact Finset.mem_sigma.mpr
          ⟨mem_neighbours.mpr ⟨u.1,Finset.mem_image_of_mem _ hu,h⟩,Finset.mem_univ _⟩
      · intro hv
        change v ∈ (neighbours allowed A).sigma (fun _ => Finset.univ) at hv
        obtain ⟨i,hi,hal⟩ := mem_neighbours.mp (Finset.mem_sigma.mp hv).1
        obtain ⟨u,hu,hui⟩ := Finset.mem_image.mp hi
        apply Finset.mem_biUnion.mpr
        refine ⟨u,hu,?_⟩
        show v ∈ Finset.univ.filter (fun v : dst => allowed u.1 v.1)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui.symm ▸ hal⟩
    have hcardS : (A.sigma (fun i => (Finset.univ : Finset (Fin (supply i))))).card =
        ∑ i ∈ A, supply i := by
      simp only [Finset.card_sigma,Finset.card_univ,Fintype.card_fin]
    have hcardT : supports.card = ∑ j ∈ neighbours allowed A, demand j := by
      simpa only [Finset.card_univ,Fintype.card_fin] using
        (Finset.card_sigma (neighbours allowed A)
          (fun j => (Finset.univ : Finset (Fin (demand j)))))
    calc
      S.card ≤ (A.sigma (fun _ => Finset.univ)).card := Finset.card_le_card inc
      _ = ∑ i ∈ A, supply i := hcardS
      _ ≤ ∑ j ∈ neighbours allowed A, demand j := weighted_bound supply demand bad total single pair A
      _ = supports.card := hcardT.symm
      _ = (S.biUnion choices).card := congrArg Finset.card dst_eq.symm
  obtain ⟨f,hf,hallow⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' choices).mp hh
  have hcard : Fintype.card src=Fintype.card dst := by
    simpa only [src,dst,Fintype.card_sigma,Fintype.card_fin] using total
  have hbij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hcard⟩
  refine ⟨Equiv.ofBijective f hbij,?_⟩
  intro u
  have hu : f u∈Finset.univ.filter (fun v : dst => allowed u.1 v.1) := hallow u
  exact (Finset.mem_filter.mp hu).2

omit [Fintype J] in
/-- The actual cyclic exclusions are two injective maps of source groups
to targets: the own and full-successor maps. -/
theorem two_exclusions (own full : I ↪ J) (j : J) :
    (forbidden (fun i g => own i≠g ∧ full i≠g) j).card≤2 := by
  classical
  let A : Finset I := Finset.univ.filter fun i => own i=j
  let B : Finset I := Finset.univ.filter fun i => full i=j
  have hA : A.card≤1 := Finset.card_le_one.mpr (by
    intro x hx y hy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    exact own.injective (hx'.trans hy'.symm))
  have hB : B.card≤1 := Finset.card_le_one.mpr (by
    intro x hx y hy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    exact full.injective (hx'.trans hy'.symm))
  have hin : forbidden (fun i g => own i≠g ∧ full i≠g) j⊆A∪B := by
    intro i hi
    have h := mem_forbidden.mp hi
    by_cases h₁ : own i=j
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁⟩))
    have h₂ : full i=j := by by_contra hn;exact h ⟨h₁,hn⟩
    exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₂⟩))
  exact (Finset.card_le_card hin).trans ((Finset.card_union_le _ _).trans (by omega))

#print axioms full_neighbours
#print axioms weighted_bound
#print axioms weighted_match
#print axioms two_exclusions
end RectangularH3.EarlyTransport46
