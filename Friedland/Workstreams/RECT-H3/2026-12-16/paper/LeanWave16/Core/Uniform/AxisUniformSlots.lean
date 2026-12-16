import AxisRationalGrid

/-! Equal slot palette with any number of Gale rows.
Unlike Profile, a representative may be an unmarked physical column;
a short last packet does not have to supply every colour. -/
namespace RectangularH3.AxisGraph
noncomputable section
variable {f k n b x h v R a d : ℕ}

theorem uniform_slots (hf : 1 ≤ f) (hk : 1 ≤ k) (hfB : f ≤ b) (hn : n ≤ b)
    (hQ : k*f ≤ b+x) (hmax : n ≤ k*f)
    (hm : v*f ≤ n) (ht : n ≤ h*(k+1)+v) :
    ∃ s : Fin n ↪ Fin b, ∃ p : Fin b ⊕ Fin x → Fin f, ∃ r : Fin f → Fin b,
      (∀ g, p (.inl (r g)) = g) ∧ MultiCapacity (realMarks s (Fin x)) p h := by
  classical
  let D := Fin k × Fin f
  let Q := Fin b ⊕ Fin x
  have hF : f ≤ k*f := by simpa using Nat.mul_le_mul_right f hk
  let w : Fin (max n f) ↪ D :=
    ⟨fun i => (⟨i.val/f,(Nat.div_lt_iff_lt_mul hf).mpr
      (i.isLt.trans_le (max_le hmax hF))⟩, hue hf i.val), by
      intro i j h
      have hq : i.val/f=j.val/f := congrArg (fun z : D => z.1.val) h
      have hr : i.val%f=j.val%f := congrArg (fun z : D => z.2.val) h
      have H := Nat.mod_add_div i.val f
      rw [hr,hq,Nat.mod_add_div] at H
      exact Fin.ext H.symm⟩
  obtain ⟨e⟩ : Nonempty (D ↪ Q) :=
    Function.Embedding.nonempty_of_card_le (by simpa [D,Q] using hQ)
  let l : Fin (max n f) ↪ Fin b := Fin.castLEEmb (max_le hn hfB)
  let l' := realMarks l (Fin x)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (e ∘ w) l'
    (e.injective.comp w.injective) l'.injective
  let z := σ ∘ e
  have hz := σ.injective.comp e.injective
  let p : Q → Fin f := Function.extend z Prod.snd (fun _ => ⟨0,hf⟩)
  have he (u : D) : p (z u) = u.2 := hz.extend_apply _ _ _
  have hmark (i : Fin (max n f)) : p (.inl (l i)) = hue hf i.val := by
    have ht : z (w i) = Sum.inl (l i) := hσ i
    rw [← ht,he]
    rfl
  let s := Fin.castLEEmb hn
  let r := Fin.castLEEmb hfB
  refine ⟨s,p,r,?_,?_⟩
  · intro g
    refine (hmark (Fin.castLE (le_max_right _ _) g)).trans ?_
    apply Fin.ext
    exact Nat.mod_eq_of_lt g.isLt
  · intro g
    let slot : Fin k ↪ Slots p g :=
      ⟨fun i => ⟨z (i,g),he _⟩, fun _ _ h => congrArg Prod.fst (hz (congrArg Subtype.val h))⟩
    have hi (i : Fin v) : i.val*f+g.val<n := by
      have := Nat.mul_le_mul_right f i.isLt
      rw [Nat.succ_mul] at this
      omega
    let own : Fin v ↪ {i : Fin n // p (realMarks s (Fin x) i)=g} :=
      ⟨fun i => ⟨⟨i.val*f+g.val,hi i⟩,by
        refine (hmark (Fin.castLE (le_max_left n f) ⟨_,hi i⟩)).trans ?_
        apply Fin.ext
        change (i.val*f+g.val)%f=g.val
        rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt g.isLt]⟩,by
        intro i j h
        have hh : i.val*f+g.val=j.val*f+g.val := congrArg (fun z => z.val.val) h
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hf (Nat.add_right_cancel hh))⟩
    have hK := Fintype.card_le_of_embedding slot
    have hV := Fintype.card_le_of_embedding own
    rw [Fintype.card_fin] at hK hV
    have ho := Fintype.card_subtype_compl (fun i : Fin n => p (realMarks s (Fin x) i)=g)
    rw [Fintype.card_fin] at ho
    have hrt := Nat.mul_le_mul_left h (Nat.add_le_add_right hK 1)
    exact ho.trans_le (by omega)

theorem uniform_block (ha : 4 ≤ a) (hdb : d+1 ≤ b) (hR : a*b=R+(L a b+d))
    (hk : 1 ≤ k) (hn : n ≤ b) (hQ : k*(d+1)+1 ≤ L a b)
    (hmax : n ≤ k*(d+1)) (hm : v*(d+1) ≤ n) (ht : n ≤ h*(k+1)+v) :
    Block a b R n h := by
  obtain ⟨s,p,r,hr,hc⟩ := uniform_slots (by omega : 1 ≤ d+1) hk hdb hn
    (by unfold L at hQ; omega : k*(d+1) ≤ b+(a-3)) hmax hm ht
  exact block_of_slots ha hdb hR s p r hr hc

#print axioms uniform_block
end
end RectangularH3.AxisGraph
