import PaddedFour
import FourOddArithmetic

/-! On the odd four-row second-normal layer, padding the even middle
dimension proves the ordinary whole-block construction directly. -/
namespace RectangularH3.Four
open Model Nodal Packing
noncomputable section

theorem four_odd_direct {b m : ℕ} (hab : 4+b=2*m+1) (hm : 6 ≤ m)
    {T : Type*} [Fintype T] (ht : Fintype.card T ≤ m) (s : T ↪ Fin (3*b-4)) :
    ∃ X : Fin (3*b-4) → Fin 4 → ℂ, ∃ Y : Fin (3*b-4) → Fin b → ℂ, Direct s X Y := by
  let x := (m-2)/2
  let y := m-2-x
  have hxy : x+y+2=m := by dsimp [x,y]; omega
  let D := sizes x y (b-1) (by dsimp [x]; omega)
    (by dsimp [x,y]; omega) (by dsimp [x,y]; omega) (by omega) (by omega)
  have hx : 0 < x := by dsimp [x]; omega
  have hy : 0 < y := by dsimp [x,y]; omega
  have hn : (0 : ℕ) = 2*(x+y+2)-((b-1)+4) := by omega
  obtain ⟨g,hg,hr⟩ := D.chosen_exists
  let M := D.model hx hy hn g
  have hM := D.actual_direct hx hy hn hg hr
  have hv (j : D.Cols) : M.v j ≠ 0 := D.node_ne_zero j
  let P := padModel M hv
  have hcB : Fintype.card (D.Cols ⊕ Unit) = b := by
    rw [Fintype.card_sum,Fintype.card_unit,D.cardCols]
    omega
  have hcP : Fintype.card P.Labels = 3*b-4 := by
    rw [card_labels,hcB]
    omega
  let eR : Fin (3*b-4) ≃ P.Labels := Fintype.equivOfCardEq (by simpa using hcP.symm)
  let eB : Fin b ≃ D.Cols ⊕ Unit := Fintype.equivOfCardEq (by simpa using hcB.symm)
  let eA : Fin 4 ≃ Ax 0 := Fintype.equivOfCardEq (by simp [Ax])
  let q : Stamps x y ↪ P.Labels :=
    ⟨fun t => .inl (.inl (D.selected t)),fun _ _ h => D.selected.injective (Sum.inl.inj (Sum.inl.inj h))⟩
  have hq : Fintype.card T ≤ Fintype.card (Stamps x y) := by rwa [cardStamps,hxy]
  exact direct_transport (s := q) (direct_relabel eA eB (padded_direct M hv hM)) eR s hq

theorem four_odd_slack_grid {b c m : ℕ} (h : Strict 4 b c)
    (hE : deficit 4 b c = L 4 b+2) (hab : 4+b=2*m+1) (hm : 6 ≤ m)
    (hc : c ≤ (expected 4 b c-c)*(m-1)) :
    GridSpan 4 b c (expected 4 b c) := by
  let r := expected 4 b c
  have hcR : c ≤ r := by
    by_contra! hh
    have hz : r-c=0 := by omega
    change c ≤ (r-c)*(m-1) at hc
    rw [hz,zero_mul] at hc
    have := h.ordered₂
    omega
  apply grid_of_complex
  apply span_of_direct (d := r-c) (w := m-1) (Nat.add_sub_of_le hcR) hc
  intro T _ ht s
  have hr : r=3*b-4 := odd_four_expected hE
  have hd (q : T ↪ Fin r) :
      ∃ X : Fin r → Fin 4 → ℂ, ∃ Y : Fin r → Fin b → ℂ, Direct q X Y := by
    revert q
    rw [hr]
    exact four_odd_direct hab hm (by omega)
  exact hd s

#print axioms four_odd_direct
#print axioms four_odd_slack_grid
end
end RectangularH3.Four
