import AxisSplitWidth

/-!
Extend the shared-slot construction of AxisSplitSlots. Reserve u actual
columns in colour zero before fitting the rainbow common core. The
remaining colours each have an independent representative. Every
permitted replacement keeps the common marks and hence the capacity.
-/
namespace RectangularH3.AxisGraph.Many
noncomputable section
variable {b x q d m u : ℕ}

abbrev Palette (m d u : ℕ) := Fin m ⊕ Fin d ⊕ Fin u

theorem palette (hd : 3≤d) (hq : 3≤q) (hm : m<q) (hu : u≤q) (hn : m+(d+u)≤b)
    (hL : d*q+q ≤ b+x+m) :
    ∃ s : Palette m d u ↪ Fin b, ∃ p : Fin b ⊕ Fin x → Fin (d+1),
      (∀ g : Fin d, p (.inl (s (.inr (.inl g)))) = g.succ) ∧
      (∀ j : Fin u, p (.inl (s (.inr (.inr j)))) = 0) ∧
      ∀ t : Fin (q+1) ↪ Fin b, (∀ i, ∃ j, t j = s (.inl i)) →
        Capacity (realMarks t (Fin x)) p := by
  classical
  have hf : 0<d := by omega
  let colour (i : Fin m) := (hue hf i.val).succ
  let count (g : Fin (d+1)) := Fintype.card {i : Fin m // colour i=g}
  let K (g : Fin (d+1)) := q-count g
  have hzero : count 0=0 := Fintype.card_eq_zero_iff.mpr
    ⟨fun i => Fin.succ_ne_zero _ i.property⟩
  have htotal : (∑ g, count g)=m := by
    simpa only [count,Fintype.card_sigma,Fintype.card_fin] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv colour)
  have hcap (g : Fin (d+1)) : (m-1)/d+1 < K g := by
    have hh : count g ≤ (m-1)/d+1 := by
      cases g using Fin.cases with
      | zero => rw [hzero];exact Nat.zero_le _
      | succ g =>
        let emb : {i : Fin m // colour i=g.succ} ↪ {i : Fin m // hue hf i.val=g} :=
          ⟨fun i => ⟨i.val,Fin.succ_injective _ i.property⟩,
            fun _ _ z => Subtype.ext (congrArg (fun j : {i : Fin m // hue hf i.val=g} => j.val) z)⟩
        exact (Fintype.card_le_of_embedding emb).trans (visits_le m hf g)
    have hh' : 3*((m-1)/d) ≤ m-1 :=
      (Nat.mul_le_mul_right _ hd).trans (Nat.mul_div_le _ _)
    dsimp [K]
    omega
  have hsum : (∑ g, K g) ≤ b+x := by
    have hh : (∑ g, K g) + (∑ g, count g) = ∑ _ : Fin (d+1), q := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro g _
      have ht := hcap g
      have hh := lt_of_le_of_lt (Nat.zero_le _) ht
      dsimp [K] at hh
      exact Nat.sub_add_cancel (by omega)
    rw [htotal,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,Nat.add_mul,one_mul] at hh
    omega
  let D := Σ g, Fin (K g)
  let Q := Fin b ⊕ Fin x
  let w : Palette m d u ↪ D :=
    ⟨Sum.elim (fun i : Fin m =>
      ⟨colour i, ⟨i.val/d+1, lt_of_le_of_lt
        (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) _) (hcap _)⟩⟩)
      (Sum.elim (fun g : Fin d => ⟨g.succ,⟨0,lt_of_le_of_lt (Nat.zero_le _) (hcap _)⟩⟩)
        (fun j : Fin u => ⟨0,⟨j.val,by dsimp [K];rw [hzero];omega⟩⟩)), by
      rintro (i|i|i) (j|j|j) h
      · have hr : i.val % d = j.val % d := congrArg Fin.val
          (Fin.succ_injective d (show (hue hf i.val).succ=(hue hf j.val).succ from
            congrArg Sigma.fst h))
        have hm' : i.val/d+1 = j.val/d+1 := congrArg (fun z : D => z.2.val) h
        have qeq := Nat.succ.inj hm'
        have H := Nat.mod_add_div i.val d
        rw [hr,qeq,Nat.mod_add_div] at H
        exact congrArg Sum.inl (Fin.ext H.symm)
      · have hh : i.val/d+1 = 0 := congrArg (fun z : D => z.2.val) h
        exact False.elim (Nat.succ_ne_zero _ hh)
      · exact False.elim (Fin.succ_ne_zero (hue hf i.val) (congrArg Sigma.fst h))
      · have hh : 0 = j.val/d+1 := congrArg (fun z : D => z.2.val) h
        exact False.elim (Nat.succ_ne_zero _ hh.symm)
      · exact congrArg Sum.inr (congrArg Sum.inl
          (Fin.succ_injective _ (congrArg Sigma.fst h)))
      · exact False.elim (Fin.succ_ne_zero _ (congrArg Sigma.fst h))
      · exact False.elim (Fin.succ_ne_zero (hue hf j.val) (congrArg Sigma.fst h.symm))
      · exact False.elim (Fin.succ_ne_zero _ (congrArg Sigma.fst h.symm))
      · exact congrArg Sum.inr (congrArg Sum.inr
          (Fin.ext (congrArg (fun z : D => z.2.val) h)))⟩
  obtain ⟨s⟩ : Nonempty (Palette m d u ↪ Fin b) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Palette] using hn)
  obtain ⟨e⟩ : Nonempty (D ↪ Q) :=
    Function.Embedding.nonempty_of_card_le (by simpa [D,Q,Fintype.card_sigma] using hsum)
  let l := realMarks s (Fin x)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (e ∘ w) l
    (e.injective.comp w.injective) l.injective
  let z := σ ∘ e
  have hz := σ.injective.comp e.injective
  let p : Q → Fin (d+1) := Function.extend z Sigma.fst (fun _ => 0)
  have he (t : D) : p (z t) = t.1 := hz.extend_apply _ _ _
  have hmKey (i : Palette m d u) : p (l i) = (w i).1 := by
    rw [← hσ]
    exact he _
  refine ⟨s,p,fun g => hmKey (.inr (.inl g)),fun j => hmKey (.inr (.inr j)),?_⟩
  intro t hcontains j
  let T := realMarks t (Fin x)
  let eK : Fin (K j) ↪ Slots p j :=
    ⟨fun k => ⟨z ⟨j,k⟩,he _⟩,fun _ _ h =>
      eq_of_heq (Sigma.mk.inj (hz (congrArg Subtype.val h))).2⟩
  choose f hf' using hcontains
  let em : {i : Fin m // colour i=j} ↪ {i : Fin (q+1) // p (T i)=j} :=
    ⟨fun i => ⟨f i.val,by
        change p (.inl (t (f i.val)))=j
        rw [hf']
        exact (hmKey (.inl i.val)).trans i.property⟩, by
      intro i k h
      have h' : f i.val=f k.val := congrArg Subtype.val h
      have h'' := congrArg t h'
      rw [hf',hf'] at h''
      exact Subtype.ext (Sum.inl.inj (s.injective h''))⟩
  have h1 := Fintype.card_le_of_embedding eK
  rw [Fintype.card_fin] at h1
  have h2 : count j ≤ Fintype.card {i : Fin (q+1) // p (T i)=j} :=
    Fintype.card_le_of_embedding em
  have h3 := Fintype.card_subtype_compl (fun i : Fin (q+1) => p (T i)=j)
  rw [Fintype.card_fin] at h3
  change Fintype.card (Outside T p j) ≤ _
  dsimp [K] at h1
  exact h3.trans_le (by omega)

#print axioms palette
end
end RectangularH3.AxisGraph.Many
