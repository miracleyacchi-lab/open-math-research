import ShortFive
namespace RectangularH3.G59
noncomputable section
open ShortPlateau QuotientBinary

theorem short_six_of_two_seeds (seed_6_20_21 : GridSpan 6 20 21 56)
    (seed_6_21_22 : GridSpan 6 21 22 59) {b u : ℕ} (hb : 6≤b) (hu : 0<u) (hg : u+2<6) :
    GridSpan 6 b (b+u) (expected 6 b (b+u)) := by
  apply short_of_direct_seeds (by decide) hb hu hg
  intro e t he ht hs
  dsimp only
  intro hR
  have hc : expected 6 (exactStart 6 u e t) (exactStart 6 u e t+u) =
      t+6*firstTick (6*D 6 u*J 6 u) (2*e+J 6 u) (ShortPlateau.slope 6 e u t).toNat := hR
  change SpanAt 6 (exactStart 6 u e t) (exactStart 6 u e t+u)
  rcases small_seed6_bound hu hg he ht hs hc with h8|⟨he'|he',hu'⟩
  · have hS := short_strict_of_gap (by decide : 4≤6) (exactStart_ge (e:=e) (u:=u) (t:=t) (by omega)) hu hg
    exact complex_of_grid (grid_through_eight 6 _ _ hS h8)
  · rw [he',hu']
    have hE : expected 6 20 (20+1)=56 := by decide
    unfold SpanAt
    rw [hE]
    exact complex_of_grid seed_6_20_21
  · rw [he',hu']
    have hE : expected 6 21 (21+1)=59 := by decide
    unfold SpanAt
    rw [hE]
    exact complex_of_grid seed_6_21_22

theorem short_five_six_of_two_seeds (seed_6_20_21 : GridSpan 6 20 21 56)
    (seed_6_21_22 : GridSpan 6 21 22 59) {a b c : ℕ} (h : Strict a b c) (ha : a=5 ∨ a=6)
    (hc : c≤L a b) :
    GridSpan a b c (expected a b c) := by
  by_cases he : c=L a b
  · exact ShortJoint.diagonal_all (by omega) (by have := h.ordered₁; omega) he
  let u := c-b
  have hg : u+2<a := by
    unfold L at hc he
    have := h.ordered₁
    have := h.ordered₂
    dsimp [u]
    omega
  have hu : 0<u := by have := h.ordered₂; dsimp [u]; omega
  have hC : c=b+u := by have := h.ordered₂; dsimp [u]; omega
  have hB := h.ordered₁
  rw [hC]
  rcases ha with rfl|rfl
  · exact short_five hB hu hg
  · exact short_six_of_two_seeds seed_6_20_21 seed_6_21_22 hB hu hg
#print axioms short_five_six_of_two_seeds
end
end RectangularH3.G59
