import X2RadoFiniteTransport0113
import X2RadoLift0113
import Mathlib.Logic.Equiv.Set

namespace RectangularH3.X1
universe u v w
open Module

private theorem singleton_representative0134
    {𝕜 : Type u} {V : Type v} {I : Type w}
    [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V] [DecidableEq I]
    (A : I → Submodule 𝕜 V) (i : I) (h : 1 ≤ finrank 𝕜 (A i)) :
    ∃ f : ({i} : Finset I) → V, LinearIndependent 𝕜 f ∧ ∀ j : ({i} : Finset I), f j ∈ A j := by
  have hn : A i ≠ ⊥ := by
    intro he
    rw [he,finrank_bot] at h
    omega
  obtain ⟨x,hx,hx0⟩ := (A i).ne_bot_iff.mp hn
  let f : ({i} : Finset I) → V := fun _ => x
  have : Subsingleton ↑({i} : Finset I) :=
    ⟨fun a b => Subtype.ext ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)⟩
  refine ⟨f, LinearIndependent.of_subsingleton ⟨i,Finset.mem_singleton_self i⟩ hx0, ?_⟩
  intro j
  simpa only [f, Finset.mem_singleton.mp j.2] using hx

private theorem finite_rado_card0134
    {𝕜 : Type u} {I : Type w} [Field 𝕜] [DecidableEq I] (n : ℕ) :
    ∀ (V : Type v) [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
      (A : I → Submodule 𝕜 V) (s : Finset I), s.card = n →
      (∀ t ⊆ s, t.card ≤ finrank 𝕜 ↑(t.sup A)) →
      ∃ z : s → V, LinearIndependent 𝕜 z ∧ ∀ j : s, z j ∈ A j := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ A s hs hall
    by_cases h0 : s = ∅
    · subst s
      exact ⟨fun _ => 0, linearIndependent_empty_type, fun j => False.elim (Finset.notMem_empty j.1 j.2)⟩
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    by_cases h1 : s.card = 1
    · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp h1
      exact singleton_representative0134 A j (by simpa using hall {j} (by rfl))
    have hbig : 1 < s.card := by
      have hp := Finset.card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
      omega
    let tight (t : Finset I) := t.Nonempty ∧ t ⊂ s ∧ finrank 𝕜 ↑(t.sup A) = t.card
    have chooseT : ∃ t : Finset I, t.Nonempty ∧ t ⊂ s ∧
        (tight t ∨ (t.card = 1 ∧ ¬ ∃ q, tight q)) := by
      by_cases hex : ∃ t, tight t
      · obtain ⟨t,hp,ht,he⟩ := hex
        exact ⟨t,hp,ht,Or.inl ⟨hp,ht,he⟩⟩
      · have hle : ({i} : Finset I) ⊆ s := Finset.singleton_subset_iff.mpr hi
        have hneq : ({i} : Finset I) ≠ s := by
          intro ee
          have e := congrArg Finset.card ee
          simp at e
          omega
        exact ⟨{i},Finset.singleton_nonempty i,lt_of_le_of_ne hle hneq,Or.inr ⟨by simp,hex⟩⟩
    obtain ⟨t,htN,htP,htMode⟩ := chooseT
    have htS : t ⊆ s := htP.le
    have htn : t.card < n := by rw [← hs]; exact Finset.card_lt_card htP
    obtain ⟨x,hx,hxm⟩ := ih t.card htn V A t rfl
      (fun u hu => hall u (hu.trans htS))
    let W := Submodule.span 𝕜 (Set.range x)
    have hW : finrank 𝕜 W = t.card := by
      simpa [W] using finrank_span_eq_card hx
    have hWle : W ≤ t.sup A := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact (Finset.le_sup (f := A) j.2) (hxm j)
    let r := s \ t
    have hrn : r.card < n := by
      have htpos := Finset.card_pos.mpr htN
      have hc := Finset.card_sdiff_add_card_eq_card htS
      change r.card + t.card = s.card at hc
      omega
    have hRest : ∀ u ⊆ r, u.card ≤ finrank 𝕜 ↑(u.sup (fun j => (A j).map W.mkQ)) := by
      intro u hu
      apply finite_quotient_hall_step0113 A W u
      by_cases hu0 : u = ∅
      · subst u
        simpa only [Finset.card_empty,zero_add] using
          Submodule.finrank_mono (show W ≤ (∅ : Finset I).sup A ⊔ W from le_sup_right)
      have huS : u ⊆ s := hu.trans Finset.sdiff_subset
      have hd : Disjoint u t := Finset.disjoint_of_subset_left hu Finset.sdiff_disjoint
      rcases htMode with ht | ⟨hone,hno⟩
      · have hWeq : W = t.sup A :=
          Submodule.eq_of_le_of_finrank_le hWle (by rw [ht.2.2,hW])
        have h := hall (u ∪ t) (Finset.union_subset huS htS)
        rw [Finset.card_union_of_disjoint hd,Finset.sup_union] at h
        rwa [hW,hWeq]
      · have huP : u ⊂ s := by
          apply lt_of_le_of_ne huS
          intro he
          obtain ⟨j,hj⟩ := htN
          have hjU : j ∈ u := by rw [he]; exact htS hj
          exact (Finset.mem_sdiff.mp (hu hjU)).2 hj
        have hlt : u.card < finrank 𝕜 ↑(u.sup A) := by
          apply lt_of_le_of_ne (hall u huS)
          intro he
          exact hno ⟨u,Finset.nonempty_iff_ne_empty.mpr hu0,huP,he.symm⟩
        have hm := Submodule.finrank_mono (show u.sup A ≤ u.sup A ⊔ W from le_sup_left)
        rw [hW,hone]
        omega
    obtain ⟨y,hy,hym⟩ := ih r.card hrn (V ⧸ W)
      (fun j => (A j).map W.mkQ) r rfl hRest
    obtain ⟨z,hz,hzl,hzr⟩ := lift_and_append_quotient_representatives0113
      (fun j : t => A j) (fun j : r => A j) x hx hxm y hy hym
    let e : s → t ⊕ r := fun j =>
      if hj : j.1 ∈ t then .inl ⟨j.1,hj⟩
      else .inr ⟨j.1,Finset.mem_sdiff.mpr ⟨j.2,hj⟩⟩
    have he : Function.Injective e := by
      intro j j' h
      apply Subtype.ext
      have he' := congrArg (Sum.elim (fun a : t => a.val) (fun a : r => a.val)) h
      simpa [e,apply_dite] using he'
    refine ⟨z ∘ e,hz.comp e he,?_⟩
    intro j
    by_cases hj : j.1 ∈ t
    · simpa [e,hj,Function.comp_def] using (hzl ⟨j.1,hj⟩).2
    · simpa [e,hj,Function.comp_def] using hzr ⟨j.1,Finset.mem_sdiff.mpr ⟨j.2,hj⟩⟩

/-- Finite vector Rado: each original subspace supplies its actual independent
representative, under the dimension inequality for every subset. -/
theorem finite_vector_rado0134
    {𝕜 : Type u} {V : Type v} {I : Type w}
    [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V] [DecidableEq I]
    (A : I → Submodule 𝕜 V) (s : Finset I)
    (hall : ∀ t ⊆ s, t.card ≤ finrank 𝕜 ↑(t.sup A)) :
    ∃ z : s → V, LinearIndependent 𝕜 z ∧ ∀ j : s, z j ∈ A j :=
  finite_rado_card0134 s.card V A s rfl hall

end RectangularH3.X1
#print axioms RectangularH3.X1.finite_vector_rado0134
