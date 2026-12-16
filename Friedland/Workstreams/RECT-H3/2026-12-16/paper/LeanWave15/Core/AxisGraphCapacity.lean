import AxisGraphDirect
import Mathlib.Logic.Equiv.Fintype

/-!
# Exact slot capacity without divisibility or aspect assumptions

Colour the marks periodically, reserve one representative per colour,
and allocate t−1−n_g slots to colour g where n_g is its mark count.
The true and auxiliary slots enter the same rank test.
-/
namespace RectangularH3.AxisGraph
noncomputable section

variable {t f b x : ℕ}

def hue (hf : 0 < f) (n : ℕ) : Fin f := ⟨n % f, Nat.mod_lt n hf⟩

def visits (t : ℕ) (hf : 0 < f) (g : Fin f) :=
  Fintype.card {i : Fin t // hue hf i.val = g}

theorem visits_sum (t : ℕ) (hf : 0 < f) :
    (∑ g, visits t hf g) = t := by
  simpa only [visits,Fintype.card_sigma,Fintype.card_fin] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv (fun i : Fin t => hue hf i.val))

theorem visits_le (t : ℕ) (hf : 0 < f) (g : Fin f) :
    visits t hf g ≤ (t-1)/f + 1 := by
  let e : {i : Fin t // hue hf i.val = g} ↪ Fin ((t-1)/f+1) :=
    ⟨fun i => ⟨i.val.val / f, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))⟩, by
      intro i j h
      apply Subtype.ext
      apply Fin.ext
      have hq : i.val.val/f = j.val.val/f := congrArg Fin.val h
      have hr : i.val.val%f = j.val.val%f := congrArg Fin.val (i.property.trans j.property.symm)
      have H := Nat.mod_add_div i.val.val f
      rw [hq,hr,Nat.mod_add_div] at H
      exact H.symm⟩
  simpa only [visits,Fintype.card_fin] using Fintype.card_le_of_embedding e

theorem cap_bound (ht : 3 ≤ t) (hf : 4 ≤ f) (g : Fin f) :
    (t-1)/f < t-1-visits t (by omega : 0 < f) g := by
  have hq : 4*((t-1)/f) ≤ t-1 :=
    (Nat.mul_le_mul_right _ hf).trans (Nat.mul_div_le _ _)
  have h := visits_le t (by omega : 0 < f) g
  omega

theorem demand_size (ht : 3 ≤ t) (hf : 4 ≤ f) (hb : (f-1)*t ≤ b+x+f) :
    Fintype.card (Σ g : Fin f, Fin (t-1-visits t (by omega : 0 < f) g)) ≤
      Fintype.card (Fin b ⊕ Fin x) := by
  let hp : 0 < f := by omega
  let D (g : Fin f) := t-1-visits t hp g
  have hs : (∑ g, D g) + t + f = f*t := by
    have hsum : (∑ g, (D g + visits t hp g + 1)) = ∑ _ : Fin f, t := by
      apply Finset.sum_congr rfl
      intro g _
      have HH := cap_bound ht hf g
      have hh := lt_of_le_of_lt (Nat.zero_le _) HH
      dsimp [D]
      omega
    simpa only [Finset.sum_add_distrib,visits_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul,mul_one] using hsum
  have hm : f*t = (f-1)*t+t := by
    conv_lhs => rw [show f = (f-1)+1 by omega,Nat.add_mul,one_mul]
  simp only [Fintype.card_sigma,Fintype.card_fin,Fintype.card_sum]
  change (∑ g, D g) ≤ b+x
  omega

theorem slot_colour (ht : 3 ≤ t) (hf : 4 ≤ f) (hb : (f-1)*t ≤ b+x+f)
    (htb : t ≤ b) (hfb : f ≤ b) :
    ∃ s : Fin t ↪ Fin b, ∃ p : Fin b ⊕ Fin x → Fin f, ∃ r : Fin f → Fin b,
      (∀ g, p (.inl (r g)) = g) ∧ Capacity (realMarks s (Fin x)) p := by
  classical
  let hp : 0 < f := by omega
  let D (g : Fin f) := t-1-visits t hp g
  let Need := Σ g : Fin f, Fin (D g)
  let Q := Fin b ⊕ Fin x
  obtain ⟨e⟩ : Nonempty (Need ↪ Q) :=
    Function.Embedding.nonempty_of_card_le (demand_size ht hf hb)
  let u : Fin (max t f) ↪ Need :=
    ⟨fun i => ⟨hue hp i.val, ⟨i.val/f, by
      apply lt_of_le_of_lt _ (cap_bound ht hf _)
      by_cases hi : i.val < t
      · exact Nat.div_le_div_right (by omega)
      · rw [Nat.div_eq_of_lt (by omega : i.val < f)]
        exact Nat.zero_le _⟩⟩, by
      intro i j h
      have hr : i.val % f = j.val % f := congrArg (fun z : Need => z.1.val) h
      have hq : i.val/f = j.val/f := congrArg (fun z : Need => z.2.val) h
      apply Fin.ext
      have H := Nat.mod_add_div i.val f
      rw [hr,hq,Nat.mod_add_div] at H
      exact H.symm⟩
  let l : Fin (max t f) ↪ Fin b := Fin.castLEEmb (by omega)
  let l' := realMarks l (Fin x)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (e ∘ u) l'
    (e.injective.comp u.injective) l'.injective
  let z := σ ∘ e
  have hz := σ.injective.comp e.injective
  let p : Q → Fin f := Function.extend z Sigma.fst (fun _ => ⟨0,hp⟩)
  have he (a : Need) : p (z a) = a.1 := hz.extend_apply _ _ _
  have hmark (i : Fin (max t f)) : p (.inl (l i)) = hue hp i.val := by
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

#print axioms slot_colour
end
end RectangularH3.AxisGraph
