import CriticalLiftG59
import SmallSeedArithmetic
import BinaryThroughEight
import ShortSeed5_10_12
namespace RectangularH3.G59
noncomputable section
open ShortPlateau QuotientBinary

theorem short_five {b u : ℕ} (hb : 5≤b) (hu : 0<u) (hg : u+2<5) :
    GridSpan 5 b (b+u) (expected 5 b (b+u)) := by
  apply short_of_direct_seeds (by decide) hb hu hg
  intro e t he ht hs
  dsimp only
  intro hR
  have hc : expected 5 (exactStart 5 u e t) (exactStart 5 u e t+u) =
      t+5*firstTick (5*D 5 u*J 5 u) (2*e+J 5 u) (ShortPlateau.slope 5 e u t).toNat := hR
  change SpanAt 5 (exactStart 5 u e t) (exactStart 5 u e t+u)
  rcases small_seed5_bound hu hg he ht hs hc with h8|⟨he',hu'⟩
  · have hS := short_strict_of_gap (by decide : 4≤5) (exactStart_ge (e:=e) (u:=u) (t:=t) (by omega)) hu hg
    exact complex_of_grid (grid_through_eight 5 _ _ hS h8)
  · rw [he',hu']
    have hE : expected 5 10 (10+2)=24 := by decide
    unfold SpanAt
    rw [hE]
    exact complex_of_grid seed_5_10_12

theorem short_five_all {b c : ℕ} (h : Strict 5 b c)
    (hc : c≤L 5 b) : GridSpan 5 b c (expected 5 b c) := by
  by_cases he : c=L 5 b
  · exact ShortJoint.diagonal_all (by decide) (by have := h.ordered₁; omega) he
  let u := c-b
  have hg : u+2<5 := by
    unfold L at hc he
    have := h.ordered₁
    have := h.ordered₂
    dsimp [u]
    omega
  have hu : 0<u := by have := h.ordered₂; dsimp [u]; omega
  have hC : c=b+u := by have := h.ordered₂; dsimp [u]; omega
  rw [hC]
  exact short_five h.ordered₁ hu hg
#print axioms short_five_all
end
end RectangularH3.G59
