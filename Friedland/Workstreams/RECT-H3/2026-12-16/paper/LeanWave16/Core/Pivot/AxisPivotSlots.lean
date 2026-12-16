import AxisGraphCapacity

/-! A common q-set and one private mark of every colour, including
the pivot colour. Each list of q common marks and one private mark
obeys the *same* slot capacity with a single physical colour chart. -/
namespace RectangularH3.AxisGraph.Pivot
noncomputable section
variable {B : Type} {b x q d : ℕ}

abbrev Keys (q d : ℕ) := Fin q ⊕ Fin (d+1)
abbrev Group (q : ℕ) := Option (Fin q)
def pick (g : Fin (d+1)) : Group q ↪ Keys q d :=
  ⟨fun i => i.elim (.inr g) Sum.inl, by
    rintro (_|i) (_|j) h <;> simp_all only [Option.elim,Sum.inl.injEq,
      reduceCtorEq]⟩

def group (s : Keys q d ↪ B) (g : Fin (d+1)) := (pick g).trans s

theorem slot_data (hd : 3 ≤ d) (hq : 3 ≤ q) (hN : q+(d+1) ≤ b)
    (hL : d*q ≤ b+x) :
    ∃ s : Keys q d ↪ Fin b, ∃ p : Fin b ⊕ Fin x → Fin (d+1),
      (∀ g, p (.inl (s (.inr g))) = g) ∧
      ∀ g, Capacity (realMarks (group s g) (Fin x)) p := by
  classical
  let hf : 0 < d+1 := by omega
  let K (g : Fin (d+1)) := q-visits q hf g
  have hcap (g : Fin (d+1)) : (q-1)/(d+1)+1 < K g := by
    have hh := cap_bound hq (by omega : 4≤d+1) g
    have := lt_of_le_of_lt (Nat.zero_le _) hh
    dsimp [K]
    omega
  have hsum : (∑ g, K g) = d*q := by
    have hh : (∑ g, K g) + (∑ g, visits q hf g) = ∑ _ : Fin (d+1), q := by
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
  let w : Keys q d ↪ D :=
    ⟨Sum.elim (fun i : Fin q =>
      ⟨hue hf i.val, ⟨i.val/(d+1)+1, lt_of_le_of_lt
        (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) _) (hcap _)⟩⟩)
      (fun g => ⟨g,⟨0,lt_of_le_of_lt (Nat.zero_le _) (hcap g)⟩⟩), by
      rintro (i|i) (j|j) h
      · have hr : i.val % (d+1) = j.val % (d+1) := congrArg (fun z : D => z.1.val) h
        have hq' : i.val/(d+1)+1 = j.val/(d+1)+1 := congrArg (fun z : D => z.2.val) h
        have qeq := Nat.succ.inj hq'
        have H := Nat.mod_add_div i.val (d+1)
        rw [hr,qeq,Nat.mod_add_div] at H
        exact congrArg Sum.inl (Fin.ext H.symm)
      · have hh : i.val/(d+1)+1 = 0 := congrArg (fun z : D => z.2.val) h
        exact False.elim (Nat.succ_ne_zero _ hh)
      · have hh : 0 = j.val/(d+1)+1 := congrArg (fun z : D => z.2.val) h
        exact False.elim (Nat.succ_ne_zero _ hh.symm)
      · exact congrArg Sum.inr (congrArg Sigma.fst h)⟩
  obtain ⟨s⟩ : Nonempty (Keys q d ↪ Fin b) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Keys] using hN)
  obtain ⟨e⟩ : Nonempty (D ↪ Q) :=
    Function.Embedding.nonempty_of_card_le (by simpa [D,Q,Fintype.card_sigma,hsum] using hL)
  let l := realMarks s (Fin x)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (e ∘ w) l
    (e.injective.comp w.injective) l.injective
  let z := σ ∘ e
  have hz := σ.injective.comp e.injective
  let p : Q → Fin (d+1) := Function.extend z Sigma.fst (fun _ => 0)
  have he (t : D) : p (z t) = t.1 := hz.extend_apply _ _ _
  have hm (i : Keys q d) : p (l i) = (w i).1 := by
    rw [← hσ]
    exact he _
  refine ⟨s,p,fun g => hm (.inr g),?_⟩
  intro g j
  let t := realMarks (group s g) (Fin x)
  let eK : Fin (K j) ↪ Slots p j :=
    ⟨fun k => ⟨z ⟨j,k⟩,he _⟩,fun _ _ h =>
      eq_of_heq (Sigma.mk.inj (hz (congrArg Subtype.val h))).2⟩
  let em : {i : Fin q // hue hf i.val = j} ↪ {i : Group q // p (t i) = j} :=
    ⟨fun i => ⟨some i.val, (hm (.inl i.val)).trans i.property⟩,
      fun _ _ h => Subtype.ext (Option.some.inj (congrArg Subtype.val h))⟩
  have h1 := Fintype.card_le_of_embedding eK
  rw [Fintype.card_fin] at h1
  have h2 : visits q hf j ≤ Fintype.card {i : Group q // p (t i) = j} :=
    Fintype.card_le_of_embedding em
  have h3 := Fintype.card_subtype_compl (fun i : Group q => p (t i) = j)
  rw [Fintype.card_option,Fintype.card_fin] at h3
  change Fintype.card (Outside t p j) ≤ _
  dsimp [K] at h1
  exact h3.trans_le (by omega)

#print axioms slot_data
end
end RectangularH3.AxisGraph.Pivot
