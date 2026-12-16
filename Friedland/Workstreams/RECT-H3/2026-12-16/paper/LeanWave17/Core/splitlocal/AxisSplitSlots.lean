import AxisSplitGrid

/-! One palette accommodates any group with the prescribed common
core. One representative of every colour is reserved in advance. -/
namespace RectangularH3.AxisGraph.Split
open Pivot
noncomputable section
variable {b x q d m : ℕ}

theorem slot_data (hd : 3 ≤ d) (hq : 3 ≤ q) (hm : m ≤ q) (hN : m+(d+1) ≤ b)
    (hL : d*q+q ≤ b+x+m) :
    ∃ s : Keys m d ↪ Fin b, ∃ p : Fin b ⊕ Fin x → Fin (d+1),
      (∀ g, p (.inl (s (.inr g))) = g) ∧
      ∀ t : Fin (q+1) ↪ Fin b, (∀ i, ∃ j, t j = s (.inl i)) →
        Capacity (realMarks t (Fin x)) p := by
  classical
  let hf : 0 < d+1 := by omega
  let K (g : Fin (d+1)) := q-visits m hf g
  have hcap (g : Fin (d+1)) : (m-1)/(d+1)+1 < K g := by
    have hh := visits_le m hf g
    have hh' : 4*((m-1)/(d+1)) ≤ m-1 :=
      (Nat.mul_le_mul_right _ (show 4≤d+1 by omega)).trans (Nat.mul_div_le _ _)
    dsimp [K]
    omega
  have hsum : (∑ g, K g) ≤ b+x := by
    have hh : (∑ g, K g) + (∑ g, visits m hf g) = ∑ _ : Fin (d+1), q := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro g _
      have ht := hcap g
      have hh := lt_of_le_of_lt (Nat.zero_le _) ht
      dsimp [K] at hh
      exact Nat.sub_add_cancel (by omega)
    rw [visits_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,Nat.add_mul,one_mul] at hh
    omega
  let D := Σ g, Fin (K g)
  let Q := Fin b ⊕ Fin x
  let w : Keys m d ↪ D :=
    ⟨Sum.elim (fun i : Fin m =>
      ⟨hue hf i.val, ⟨i.val/(d+1)+1, lt_of_le_of_lt
        (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) _) (hcap _)⟩⟩)
      (fun g => ⟨g,⟨0,lt_of_le_of_lt (Nat.zero_le _) (hcap g)⟩⟩), by
      rintro (i|i) (j|j) h
      · have hr : i.val % (d+1) = j.val % (d+1) := congrArg (fun z : D => z.1.val) h
        have hm' : i.val/(d+1)+1 = j.val/(d+1)+1 := congrArg (fun z : D => z.2.val) h
        have qeq := Nat.succ.inj hm'
        have H := Nat.mod_add_div i.val (d+1)
        rw [hr,qeq,Nat.mod_add_div] at H
        exact congrArg Sum.inl (Fin.ext H.symm)
      · have hh : i.val/(d+1)+1 = 0 := congrArg (fun z : D => z.2.val) h
        exact False.elim (Nat.succ_ne_zero _ hh)
      · have hh : 0 = j.val/(d+1)+1 := congrArg (fun z : D => z.2.val) h
        exact False.elim (Nat.succ_ne_zero _ hh.symm)
      · exact congrArg Sum.inr (congrArg Sigma.fst h)⟩
  obtain ⟨s⟩ : Nonempty (Keys m d ↪ Fin b) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Keys] using hN)
  obtain ⟨e⟩ : Nonempty (D ↪ Q) :=
    Function.Embedding.nonempty_of_card_le (by simpa [D,Q,Fintype.card_sigma] using hsum)
  let l := realMarks s (Fin x)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (e ∘ w) l
    (e.injective.comp w.injective) l.injective
  let z := σ ∘ e
  have hz := σ.injective.comp e.injective
  let p : Q → Fin (d+1) := Function.extend z Sigma.fst (fun _ => 0)
  have he (t : D) : p (z t) = t.1 := hz.extend_apply _ _ _
  have hm (i : Keys m d) : p (l i) = (w i).1 := by
    rw [← hσ]
    exact he _
  refine ⟨s,p,fun g => hm (.inr g),?_⟩
  intro t hcontains j
  let T := realMarks t (Fin x)
  let eK : Fin (K j) ↪ Slots p j :=
    ⟨fun k => ⟨z ⟨j,k⟩,he _⟩,fun _ _ h =>
      eq_of_heq (Sigma.mk.inj (hz (congrArg Subtype.val h))).2⟩
  choose f hf' using hcontains
  let em : {i : Fin m // hue hf i.val=j} ↪ {i : Fin (q+1) // p (T i)=j} :=
    ⟨fun i => ⟨f i.val,by
        change p (.inl (t (f i.val)))=j
        rw [hf']
        exact (hm (.inl i.val)).trans i.property⟩, by
      intro i k h
      have h' : f i.val=f k.val := congrArg Subtype.val h
      have h'' := congrArg t h'
      rw [hf',hf'] at h''
      exact Subtype.ext (Sum.inl.inj (s.injective h''))⟩
  have h1 := Fintype.card_le_of_embedding eK
  rw [Fintype.card_fin] at h1
  have h2 : visits m hf j ≤ Fintype.card {i : Fin (q+1) // p (T i)=j} :=
    Fintype.card_le_of_embedding em
  have h3 := Fintype.card_subtype_compl (fun i : Fin (q+1) => p (T i)=j)
  rw [Fintype.card_fin] at h3
  change Fintype.card (Outside T p j) ≤ _
  dsimp [K] at h1
  exact h3.trans_le (by omega)

#print axioms slot_data
end
end RectangularH3.AxisGraph.Split
