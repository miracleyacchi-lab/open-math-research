import AxisMultiDirect

/-! Finite integer profiles for heterogeneous Gale packets.
Every allocated slot is realized by a genuine pair or a star centre. -/
namespace RectangularH3.AxisGraph
noncomputable section

variable {a b d R n h c : ℕ}

def Profile (a b d n h : ℕ) : Prop :=
  n ≤ b ∧ ∃ m K : Fin (d+1) → ℕ, (∑ g, m g) = n ∧ (∑ g, K g) ≤ b+(a-3) ∧
    ∀ g, 1 ≤ m g ∧ m g ≤ K g ∧ n ≤ m g + h * (K g+1)

theorem block_profile (ha : 4 ≤ a) (hR : a*b=R+(L a b+d))
    (hp : Profile a b d n h) : Block a b R n h := by
  classical
  obtain ⟨hnb,m,K,hmark,hK,H⟩ := hp
  have hdb : d+1 ≤ b := by
    have hh : (∑ _ : Fin (d+1), 1) ≤ ∑ g, m g :=
      Finset.sum_le_sum (fun g _ => (H g).1)
    rw [hmark] at hh
    simpa using hh.trans hnb
  let S := Σ g, Fin (m g)
  let D := Σ g, Fin (K g)
  let Q := Fin b ⊕ Fin (a-3)
  let t : Fin n ≃ S := Fintype.equivOfCardEq (by simpa [S,Fintype.card_sigma] using hmark.symm)
  let w : S ↪ D :=
    ⟨fun i => ⟨i.1,Fin.castLE (H i.1).2.1 i.2⟩, by
      rintro ⟨g,i⟩ ⟨k,j⟩ hh
      have he : g=k := congrArg Sigma.fst hh
      subst k
      have he' : i.val=j.val := congrArg (fun j : D => j.2.val) hh
      rw [Fin.ext he']⟩
  obtain ⟨e⟩ : Nonempty (D ↪ Q) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Q,D,Fintype.card_sigma] using hK)
  let s := Fin.castLEEmb hnb
  let l := realMarks s (Fin (a-3))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (e ∘ w ∘ t) l
    (e.injective.comp (w.injective.comp t.injective)) l.injective
  let z := σ ∘ e
  have hz := σ.injective.comp e.injective
  let p : Q → Fin (d+1) := Function.extend z Sigma.fst (fun _ => 0)
  have he (q : D) : p (z q) = q.1 := hz.extend_apply _ _ _
  have hm (g : Fin (d+1)) (i : Fin (m g)) : p (l (t.symm ⟨g,i⟩)) = g := by
    rw [← hσ]
    change p (z (w (t (t.symm ⟨g,i⟩)))) = g
    rw [t.apply_symm_apply,he]
    rfl
  let r (g : Fin (d+1)) := s (t.symm ⟨g,⟨0,(H g).1⟩⟩)
  apply block_of_slots ha hdb hR s p r (fun g => hm g _)
  intro g
  let eK : Fin (K g) ↪ Slots p g := ⟨fun j => ⟨z ⟨g,j⟩,he _⟩, by
    intro i j h
    exact eq_of_heq (Sigma.mk.inj (hz (congrArg Subtype.val h))).2⟩
  let em : Fin (m g) ↪ {i : Fin n // p (l i) = g} := ⟨fun i => ⟨t.symm ⟨g,i⟩,hm g i⟩,by
    intro i j h
    exact eq_of_heq (Sigma.mk.inj (t.symm.injective (congrArg Subtype.val h))).2⟩
  have h1 := Fintype.card_le_of_embedding eK
  have h2 := Fintype.card_le_of_embedding em
  rw [Fintype.card_fin] at h1 h2
  have h3 := Nat.mul_le_mul_left h (Nat.add_le_add_right h1 1)
  have h4 := (H g).2.2
  have hp' := Fintype.card_subtype_compl (fun i : Fin n => p (l i) = g)
  rw [Fintype.card_fin] at hp'
  change Fintype.card (Outside l p g) ≤ _
  exact hp'.trans_le (by omega)

theorem grid_profiles {T : Type} [Fintype T]
    (ha : 4 ≤ a) (hR : a*b=R+(L a b+d))
    (n h : T → ℕ) (hr : ∀ t, n t ≤ R)
    (hc : c + (∑ t, h t) ≤ R) (hcaps : R ≤ ∑ t, n t)
    (hb : ∀ t, Profile a b d (n t) (h t)) : GridSpan a b c R :=
  grid_of_complex (assemble n h hr hc hcaps (fun t => block_profile ha hR (hb t)))

#print axioms block_profile
#print axioms grid_profiles
end
end RectangularH3.AxisGraph
