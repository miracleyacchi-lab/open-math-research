import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
namespace RectangularH3.SharedSpine
open Module
private theorem avoid_finite_submodules
    {K V I : Type} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    [Finite I] (S : I → Submodule K V) (hS : ∀ i, S i ≠ ⊤) :
    ∃ x : V, ∀ i, x ∉ S i := by
  classical
  let _ := Fintype.ofFinite I
  suffices H : ∀ t : Finset I, ∃ x : V, ∀ i ∈ t, x ∉ S i by
    obtain ⟨x,hx⟩ := H Finset.univ
    exact ⟨x, fun i => hx i (Finset.mem_univ _)⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i t hi ih =>
    obtain ⟨x,hx⟩ := ih
    by_cases hxi : x ∈ S i
    · obtain ⟨y,hy⟩ : ∃ y, y ∉ S i := by
        by_contra! hn
        exact hS i (top_unique fun z _ => hn z)
      let B : I → Set K := fun j => {a | x + a • y ∈ S j}
      have Bfin (j) (hj : j ∈ t) : (B j).Finite := by
        by_cases hyj : y ∈ S j
        · have hem : B j = ∅ := by
            ext a
            simp only [B,Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
            rw [(S j).add_mem_iff_left ((S j).smul_mem a hyj)]
            exact hx j hj
          rw [hem]
          exact Set.finite_empty
        · apply Set.Subsingleton.finite
          intro a ha b hb
          by_contra hab
          have hc : (a-b) • y ∈ S j := by
            have hc' : x + a • y - (x + b • y) ∈ S j := (S j).sub_mem ha hb
            convert hc' using 1
            rw [sub_smul]
            abel
          exact hyj (((S j).smul_mem_iff (sub_ne_zero.mpr hab)).mp hc)
      let T : Set K := {0} ∪ ⋃ j ∈ t, B j
      have hf : T.Finite := (Set.finite_singleton 0).union
        (t.finite_toSet.biUnion (fun j hj => Bfin j hj))
      obtain ⟨a,ha⟩ := hf.exists_notMem
      have ha0 : a ≠ 0 := fun e => ha (Or.inl e)
      refine ⟨x + a • y, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [(S j).add_mem_iff_right hxi, (S j).smul_mem_iff ha0]
        exact hy
      · exact fun h => ha (Or.inr (Set.mem_iUnion₂.mpr ⟨j,hj,h⟩))
    · exact ⟨x, fun j hj => (Finset.mem_insert.mp hj).elim
        (fun e => by subst j; exact hxi) (hx j)⟩

/-- FULL_MULTIBATCH §2(2): a single first-batch bottom-row space avoids all other paired row spaces. -/
theorem common_first_bottom_rows
    {K V I : Type} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Finite I]
    (C P : I → Submodule K V) (d : ℕ)
    (hd : d ≤ finrank K V)
    (h : ∀ i, finrank K (C i ⊔ P i : Submodule K V) + d ≤ finrank K V) :
    ∃ W : Submodule K V, finrank K W = d ∧ ∀ i, Disjoint (C i ⊔ P i) W := by
  induction d with
  | zero =>
    exact ⟨⊥, finrank_bot K V, fun i => disjoint_bot_right⟩
  | succ d ih =>
    obtain ⟨W,hW,hWD⟩ := ih (by omega) (fun i => by have := h i; omega)
    let S : Option I → Submodule K V := fun i => i.elim W (fun i => (C i ⊔ P i) ⊔ W)
    have hs : ∀ i, S i ≠ ⊤ := by
      intro i eq
      have heq := congrArg (fun X : Submodule K V => finrank K X) eq
      rw [finrank_top] at heq
      cases i with
      | none =>
        change finrank K W = _ at heq
        omega
      | some i =>
        change finrank K ((C i ⊔ P i) ⊔ W : Submodule K V) = _ at heq
        have hh := Submodule.finrank_sup_add_finrank_inf_eq (C i ⊔ P i) W
        rw [(hWD i).eq_bot, finrank_bot, add_zero, hW] at hh
        have := h i
        omega
    obtain ⟨v,hv⟩ := avoid_finite_submodules S hs
    have hvW : v ∉ W := hv none
    refine ⟨W ⊔ Submodule.span K {v}, ?_, ?_⟩
    · rw [Submodule.finrank_sup_span_singleton hvW, hW]
    · intro i
      apply disjoint_iff.mpr
      have hvP : v ∉ (C i ⊔ P i) ⊔ W := hv (some i)
      have hu := Submodule.finrank_sup_add_finrank_inf_eq (C i ⊔ P i) (W ⊔ Submodule.span K {v})
      rw [← sup_assoc, Submodule.finrank_sup_span_singleton hvP,
        Submodule.finrank_sup_span_singleton hvW, hW] at hu
      have hh := Submodule.finrank_sup_add_finrank_inf_eq (C i ⊔ P i) W
      rw [(hWD i).eq_bot, finrank_bot, add_zero, hW] at hh
      apply Submodule.finrank_eq_zero.mp
      omega
#print axioms common_first_bottom_rows
end RectangularH3.SharedSpine
