import GraphSlotsG59
import GraphConditionsG59
namespace RectangularH3.ShortEdges
noncomputable section
set_option linter.unusedSimpArgs false
open scoped BigOperators

theorem actual_single_graph {a k r : ℕ} (ha : 4≤a) (hk : 1≤k) (hd : 2*r=a*k+(a-1)) :
    ∃ e : Fin r → Bool → Fin a, ∃ R : Fin r → Option (Fin a), ∃ high : Fin a → Bool,
      (∀ t, e t false ≠ e t true) ∧
      (∀ i, Fintype.card (G59.Inc r e i) = if high i then k+1 else k) ∧
      (∀ l, high l=false → Nonempty (G59.GraphPair e R high l)) := by
  classical
  obtain ⟨f,hf⟩ := reserve_one_pairing ha hk hd
  have hr : 1≤r := by
    have hh : a*k ≥ a*1 := Nat.mul_le_mul_left _ hk
    omega
  let E : Fin r ≃ Option (Fin (r-1)) := Fintype.equivOfCardEq (by simp; omega)
  let V : SV a ≃ Fin a := Fintype.equivFinOfCardEq (by simp [SV]; omega)
  let f' := (edgeEndEquiv (r-1)).trans (f.trans (sExpand a k))
  let occ : Fin r × Bool ≃ (Σ v : SV a, Fin (sTotal a k v)) :=
    (Equiv.prodCongr E (Equiv.refl Bool)).trans <|
      (optionEnds (r-1)).trans <| (Equiv.sumCongr f' (Equiv.refl Bool)).trans (sInflate a k)
  let e : Fin r → Bool → Fin a := fun t b => V (occ (t,b)).1
  let t₀ := E.symm none
  let i₀ := V (.inl false)
  let l₀ := V (.inl true)
  let j₀ := V (.inr (.inl ()))
  let high (i : Fin a) : Bool := decide (i≠l₀)
  let R (t : Fin r) : Option (Fin a) := if t=t₀ then some l₀ else none
  have enone (t : Fin r) (h : E t = none) (b) :
      (occ (t,b)).1 = sVertex b := by
    simp only [occ,Equiv.trans_apply,Equiv.prodCongr_apply,Equiv.sumCongr_apply,
      Prod.map_apply,Equiv.refl_apply,Sum.map_inl,Sum.map_inr,optionEnds,Equiv.coe_fn_mk,h,Option.elim_none]
    exact sInflate_reserve a k b
  have esome (t : Fin r) (n : Fin (r-1)) (h : E t=some n) (b) :
      sPart (occ (t,b)).1 = (f (if b then .inr n else .inl n)).1 := by
    simp only [occ,Equiv.trans_apply,Equiv.prodCongr_apply,Equiv.sumCongr_apply,
      Prod.map_apply,Equiv.refl_apply,Sum.map_inl,Sum.map_inr,optionEnds,Equiv.coe_fn_mk,h,Option.elim_some,
      sInflate_base,f',sExpand_part,edgeEndEquiv]
  have er₀ : e t₀ false=i₀ := by
    exact congrArg V (enone t₀ (E.apply_symm_apply none) false)
  have er₁ : e t₀ true=j₀ := by
    exact congrArg V (enone t₀ (E.apply_symm_apply none) true)
  have hoff (t : Fin r) (ht : t≠t₀) (b : Bool) : e t b=i₀ → ¬ ∃ g, e t g=l₀ := by
    intro hI ⟨g,hL⟩
    have bne : b≠g := by
      intro he
      subst g
      exact Bool.false_ne_true (Sum.inl.inj (V.injective (hI.symm.trans hL)))
    have hb : (occ (t,b)).1 = .inl false := V.injective hI
    have hl : (occ (t,g)).1 = .inl true := V.injective hL
    cases ht' : E t with
    | none => exact ht (E.injective (ht'.trans (E.apply_symm_apply none).symm))
    | some n =>
      have h₁ := esome t n ht' b
      have h₂ := esome t n ht' g
      rw [hb] at h₁
      rw [hl] at h₂
      have he := h₁.symm.trans h₂
      cases b <;> cases g
      · exact bne rfl
      · exact hf n he
      · exact hf n he.symm
      · exact bne rfl
  let hh (t : Fin r) : e t false ≠ e t true := by
    intro he
    have hp := V.injective he
    cases ht : E t with
    | none =>
      rw [enone t ht false,enone t ht true] at hp
      simp [sVertex] at hp
    | some n =>
      have h₁ := esome t n ht false
      have h₂ := esome t n ht true
      rw [hp] at h₁
      exact hf n (h₁.symm.trans h₂)
  refine ⟨e,R,high,hh,?_,?_⟩
  · intro i
    have he : Fintype.card (G59.Inc r e i) = sTotal a k (V.symm i) := by
      have H := card_inc_of_slots (sTotal a k) occ (V.symm i)
      have hE : G59.Inc r e i ≃ {t : Fin r × Bool // (occ t).1=V.symm i} :=
        Equiv.subtypeEquiv (Equiv.refl _) fun t =>
          (V.eq_symm_apply).symm
      exact (Fintype.card_congr hE).trans H
    rw [he]
    have hi : i=l₀ ↔ V.symm i = .inl true := (V.symm_apply_eq).symm
    rcases hiv : V.symm i with (b | (⟨⟩ | v))
    · cases b <;> simp [sTotal,sRight,singleQuota,high,hi,hiv]
    · simp [sTotal,sRight,singleQuota,high,hi,hiv]
    · simp [sTotal,sRight,singleQuota,high,hi,hiv]
  · intro l hl
    have hl' : l=l₀ := by
      by_contra hn
      simp [high,hn] at hl
    subst l
    have hI : high i₀=true := by
      have hn : i₀≠l₀ := fun H => Bool.false_ne_true (Sum.inl.inj (V.injective H))
      simp [high,hn]
    have hn : j₀≠l₀ := fun H => Sum.inr_ne_inl (V.injective H)
    exact ⟨G59.pair_of_edge e R hh high l₀ i₀ j₀ t₀ hI er₀ er₁ hl hn
      (by simp [R]) (fun t ht _ => by simp [R,ht])
      (fun t ht ⟨b,hb⟩ => hoff t ht b hb)⟩

#print axioms actual_single_graph
end
end RectangularH3.ShortEdges
