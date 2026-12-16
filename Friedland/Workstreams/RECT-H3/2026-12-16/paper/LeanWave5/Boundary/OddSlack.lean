import FreeRow

/-! All odd second-normal formats with a>=5 for which the critical slack
allows ordinary whole-block packing. No width/aspect restriction remains.
Only the strict integer-budget remainder needs the shared-pivot step. -/
namespace RectangularH3.Four
open Nodal Model Packing
noncomputable section

variable {a b c m : ℕ}

theorem odd_direct_large (h : Strict a b c) (ha : 5 ≤ a)
    (hE : deficit a b c = L a b + 2) (hab : a+b = 2*m+1) (hm : 6 ≤ m)
    {T : Type} [Fintype T] (hh : Fintype.card T ≤ m) (s : T ↪ Fin (expected a b c)) :
    ∃ x : Fin (expected a b c) → Fin a → ℂ,
      ∃ y : Fin (expected a b c) → Fin b → ℂ, Direct s x y := by
  let t := (m-2)/2
  let u := (m-2)-t
  let n := a-5
  let r := expected a b c
  have hn' : a = n+5 := by dsimp [n]; omega
  have htm : t+u+2 = m := by dsimp [t,u]; omega
  have hb := h.ordered₁
  let D := sizes t u b (by dsimp [t]; omega) (by dsimp [t,u]; omega)
    (by dsimp [t,u]; omega) (by omega) (by omega)
  have hn : n = 2*(t+u+2)-(b+4) := by dsimp [n]; omega
  have ht : 0 < t := by dsimp [t]; omega
  have hu : 0 < u := by dsimp [t,u]; omega
  obtain ⟨M,hM⟩ := D.actual_exists ht hu hn
  have hL : L a b = 2*m-1 := by unfold L; omega
  have hE' : deficit a b c = 2*m+1 := by omega
  have hsum : a*b = r+(2*m+1) := by
    unfold deficit at hE'
    change _ - r = _ at hE'
    omega
  have hcard : Fintype.card (FreeLabels M) = r := by
    rw [card_free_labels,card_labels,D.cardCols]
    have hb4 : 4 ≤ b := (by omega : 4 ≤ a).trans hb
    have hb_eq : b=(b-4)+4 := by omega
    have hEq : (n+5)*((b-4)+4) =
        ((b-4)+4 + ((b-4)+3) + (b-4) + 1 + n*((b-4)+3) + ((b-4)+3)) +
          ((n+5)+((b-4)+4)) := by ring
    have hEq' : a*b =
        (b+(b-1)+(b-4)+1+n*(b-1)+(b-1))+(a+b) := by
      rwa [← hn',← hb_eq,show (b-4)+3=b-1 by omega] at hEq
    omega
  let eR : Fin r ≃ FreeLabels M := Fintype.equivOfCardEq (by simpa using hcard.symm)
  let eA : Fin a ≃ FreeAxes n := Fintype.equivOfCardEq (by
    change Fintype.card (Fin a) = Fintype.card ((Fin 4 ⊕ Fin n) ⊕ Unit)
    simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_unit]
    omega)
  let eB : Fin b ≃ D.Cols := Fintype.equivOfCardEq (by simp [D.cardCols])
  let s' : Stamps t u ↪ FreeLabels M :=
    ⟨fun p => Sum.inl (Sum.inl (D.selected p)),
      fun _ _ h => D.selected.injective (Sum.inl.inj (Sum.inl.inj h))⟩
  have hts : Fintype.card T ≤ Fintype.card (Stamps t u) := by
    rw [cardStamps,htm]
    omega
  exact direct_transport (s := s') (direct_relabel eA eB (free_direct M hM)) eR s hts

theorem odd_slack_large (h : Strict a b c) (ha : 5 ≤ a)
    (hE : deficit a b c = L a b + 2) (hab : a+b = 2*m+1) (hm : 6 ≤ m)
    (hc₀ : c ≤ (expected a b c-c)*(m-1)) : GridSpan a b c (expected a b c) := by
  have hc : c ≤ expected a b c := by
    by_contra! hh
    have hr : expected a b c-c = 0 := by omega
    rw [hr,zero_mul] at hc₀
    have hbc := h.ordered₂
    omega
  apply grid_of_complex
  apply span_of_direct (d := expected a b c-c) (w := m-1) (Nat.add_sub_of_le hc) hc₀
  intro T _ hh s
  exact odd_direct_large h ha hE hab hm (by omega) s

theorem odd_slack_grid (h : Strict a b c) (ha : 5 ≤ a)
    (hE : deficit a b c = L a b + 2) (hab : a+b = 2*m+1)
    (hc₀ : c ≤ (expected a b c-c)*(m-1)) : GridSpan a b c (expected a b c) := by
  by_cases hm : 6 ≤ m
  · exact odd_slack_large h ha hE hab hm hc₀
  · exact grid_through_six a b c h (by omega)

#print axioms odd_slack_grid
end
end RectangularH3.Four
