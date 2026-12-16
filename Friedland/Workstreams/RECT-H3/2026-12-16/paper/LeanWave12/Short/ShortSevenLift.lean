import ShortFive
import ShortSevenArithmetic

namespace RectangularH3.G59
noncomputable section
open ShortPlateau

theorem short_seven_of_list
    (seeds : ∀ b u, (b,u)∈seedSevenList → GridSpan 7 b (b+u) (expected 7 b (b+u)))
    {b c : ℕ} (h : Strict 7 b c) (hc : c≤L 7 b) : GridSpan 7 b c (expected 7 b c) := by
  by_cases hd : c=L 7 b
  · exact ShortJoint.diagonal_all (by decide) (by have := h.ordered₁; omega) hd
  let u := c-b
  have hu : 0<u := by have := h.ordered₂; dsimp [u]; omega
  have hg : u+2<7 := by
    have := h.ordered₁
    have := h.ordered₂
    unfold L at hc hd
    dsimp [u]
    omega
  have hC : c=b+u := by have := h.ordered₂; dsimp [u]; omega
  rw [hC]
  apply short_of_direct_seeds (by decide) h.ordered₁ hu hg
  intro e t he ht hs
  dsimp only
  intro hR
  have hr : expected 7 (exactStart 7 u e t) (exactStart 7 u e t+u) =
      t+7*firstTick (7*D 7 u*J 7 u) (2*e+J 7 u) (ShortPlateau.slope 7 e u t).toNat := hR
  change SpanAt 7 (exactStart 7 u e t) (exactStart 7 u e t+u)
  rcases seed_seven_bound hu hg he ht hs hr with h8 | hlist
  · have hS := short_strict_of_gap (by decide : 4≤7)
      (exactStart_ge (e:=e) (u:=u) (t:=t) (by omega)) hu hg
    exact complex_of_grid (grid_through_eight 7 _ _ hS h8)
  · exact complex_of_grid (seeds _ _ hlist)

#print axioms short_seven_of_list
end
end RectangularH3.G59
