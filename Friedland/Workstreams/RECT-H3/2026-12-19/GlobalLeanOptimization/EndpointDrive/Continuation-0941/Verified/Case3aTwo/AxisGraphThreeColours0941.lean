import AxisGraphCapacity

namespace RectangularH3.AxisGraph
noncomputable section
variable {t b x : ℕ}

/-- The earlier four-colour allocator only needs the actual slot reserve.
Three colours satisfy it whenever at least five marks are allotted. -/
theorem cap_bound_three (ht : 5 ≤ t) (g : Fin 3) :
    (t-1)/3 < t-1-visits t (by decide : 0 < (3:ℕ)) g := by
  have hv := visits_le t (by decide : 0 < (3:ℕ)) g
  omega

theorem demand_size_three (ht : 5 ≤ t) (hb : (3-1)*t ≤ b+x+3) :
    Fintype.card (Σ g : Fin 3, Fin (t-1-visits t (by omega : 0 < 3) g)) ≤
      Fintype.card (Fin b ⊕ Fin x) := by
  let hp : 0 < 3 := by omega
  let D (g : Fin 3) := t-1-visits t hp g
  have hs : (∑ g, D g) + t + 3 = 3*t := by
    have hsum : (∑ g, (D g + visits t hp g + 1)) = ∑ _ : Fin 3, t := by
      apply Finset.sum_congr rfl
      intro g _
      have HH := cap_bound_three ht g
      have hh := lt_of_le_of_lt (Nat.zero_le _) HH
      dsimp [D]
      omega
    simpa only [Finset.sum_add_distrib,visits_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul,mul_one] using hsum
  have hm : 3*t = (3-1)*t+t := by omega
  simp only [Fintype.card_sigma,Fintype.card_fin,Fintype.card_sum]
  change (∑ g, D g) ≤ b+x
  omega


theorem slot_colour_three (ht : 5 ≤ t) (hb : (3-1)*t ≤ b+x+3)
    (htb : t ≤ b) (hfb : 3 ≤ b) :
    ∃ s : Fin t ↪ Fin b, ∃ p : Fin b ⊕ Fin x → Fin 3, ∃ r : Fin 3 → Fin b,
      (∀ g, p (.inl (r g)) = g) ∧ Capacity (realMarks s (Fin x)) p := by
  classical
  let hp : 0 < 3 := by omega
  let D (g : Fin 3) := t-1-visits t hp g
  let Need := Σ g : Fin 3, Fin (D g)
  let Q := Fin b ⊕ Fin x
  obtain ⟨e⟩ : Nonempty (Need ↪ Q) :=
    Function.Embedding.nonempty_of_card_le (demand_size_three ht hb)
  let u : Fin (max t 3) ↪ Need :=
    ⟨fun i => ⟨hue hp i.val, ⟨i.val/3, by
      apply lt_of_le_of_lt _ (cap_bound_three ht _)
      by_cases hi : i.val < t
      · exact Nat.div_le_div_right (by omega)
      · rw [Nat.div_eq_of_lt (by omega : i.val < 3)]
        exact Nat.zero_le _⟩⟩, by
      intro i j h
      have hr : i.val % 3 = j.val % 3 := congrArg (fun z : Need => z.1.val) h
      have hq : i.val/3 = j.val/3 := congrArg (fun z : Need => z.2.val) h
      apply Fin.ext
      have H := Nat.mod_add_div i.val 3
      rw [hr,hq,Nat.mod_add_div] at H
      exact H.symm⟩
  let l : Fin (max t 3) ↪ Fin b := Fin.castLEEmb (by omega)
  let l' := realMarks l (Fin x)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (e ∘ u) l'
    (e.injective.comp u.injective) l'.injective
  let z := σ ∘ e
  have hz := σ.injective.comp e.injective
  let p : Q → Fin 3 := Function.extend z Sigma.fst (fun _ => ⟨0,hp⟩)
  have he (a : Need) : p (z a) = a.1 := hz.extend_apply _ _ _
  have hmark (i : Fin (max t 3)) : p (.inl (l i)) = hue hp i.val := by
    have hh : z (u i) = Sum.inl (l i) := hσ i
    rw [← hh,he]
    rfl
  let s := Fin.castLEEmb htb
  let r := Fin.castLEEmb hfb
  refine ⟨s,p,r,?_,?_⟩
  · intro g
    refine (hmark (Fin.castLE (le_max_right _ _) g)).trans ?_
    apply Fin.ext
    exact Nat.mod_eq_of_lt g.isLt
  · intro g
    let all : Fin (D g) ↪ Slots p g :=
      ⟨fun k => ⟨z ⟨g,k⟩, he _⟩, fun _ _ h => by
        have h' := hz (congrArg Subtype.val h)
        exact (Sigma.mk.inj h').2 |> eq_of_heq⟩
    have hsl : D g ≤ Fintype.card (Slots p g) := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding all
    have hm : (fun i : Fin t => p (realMarks s (Fin x) i)) =
        (fun i : Fin t => hue hp i.val) := by
      funext i
      exact hmark (Fin.castLE (le_max_left _ _) i)
    have hn : Fintype.card (Outside (realMarks s (Fin x)) p g) = t-visits t hp g := by
      have hcompl := Fintype.card_subtype_compl
        (fun i : Fin t => p (realMarks s (Fin x) i) = g)
      rw [Fintype.card_fin] at hcompl
      refine hcompl.trans ?_
      apply congrArg (t - ·)
      exact Fintype.card_congr (Equiv.subtypeEquivRight (fun i =>
        iff_of_eq (congrArg (· = g) (congrFun hm i))))
    dsimp only [D] at hsl
    omega


#print axioms cap_bound_three
#print axioms slot_colour_three
end
end RectangularH3.AxisGraph
