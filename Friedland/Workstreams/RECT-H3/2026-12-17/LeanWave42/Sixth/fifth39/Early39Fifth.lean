import Early39FifthBands
import Early39ThresholdPower
import Early39Fourth
import BinaryScope5_9
import BinaryScope6_8
import BinaryScope6_9
import BinaryScope7_7
import BinaryScope7_8
import BinaryScope8_8
import PairComplete36

/-!
Unrestricted fifth excess. Above L=15 all remainders including
the fourth use a single coloured central-binomial criterion.
Below L=15, use established unbounded-third-axis pair modules,
three exact board projections and one coloured primitive period.
-/
namespace RectangularH3.AxisGraph.Many
open Binary
variable {a b c : ℕ}

private theorem fifth_small (H : Strict a b c) (hE : deficit a b c=L a b+5)
    (ha : 5≤ a) (hL : L a b<15) :
    GridSpan a b c (expected a b c) := by
  have hb := H.ordered₁
  have hl : a+b≤16 := by unfold L at hL;omega
  have h : a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases h with rfl|rfl|rfl|rfl
  · have h : b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact all_grid_5_5 H
    · exact all_grid_5_6 H
    · exact all_grid_5_7 H
    · exact all_grid_5_8 H
    · exact all_grid_5_9 H
    · exact fifth_5_10 H hE
    · exact fifth_5_11 H hE
  · have h : b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl
    · exact all_grid_6_6 H
    · exact all_grid_6_7 H
    · exact all_grid_6_8 H
    · exact all_grid_6_9 H
    · exact fifth_6_10 H hE
  · have h : b=7 ∨ b=8 ∨ b=9 := by omega
    rcases h with rfl|rfl|rfl
    · exact all_grid_7_7 H
    · exact all_grid_7_8 H
    · exact fifth_7_9 H hE
  · have h : b=8 := by omega
    rcases h with rfl
    · exact all_grid_8_8 H

theorem fifth (H : Strict a b c) (hE : deficit a b c=L a b+5) :
    GridSpan a b c (expected a b c) := by
  have ha := H.first
  have hb := H.ordered₁
  by_cases h4 : a=4
  · subst a
    exact RectangularH3.Four.Jet.four_complete b c H
  by_cases hl : L a b<15
  · exact fifth_small H hE (by omega) hl
  refine rainbow_area H hE (by decide) (by change 15≤ L a b;omega) ?_
  have hz : a*b+16=(a-4)*(b-4)+4*(a+b) := by
    conv_lhs => rw [show a=a-4+4 by omega,show b=b-4+4 by omega]
    rw [show a+b=(a-4)+(b-4)+8 by omega]
    ring
  rw [show toll 5=10 by decide]
  unfold L at hl ⊢
  omega

theorem strict_through_fifth (H : Strict a b c) (hE : deficit a b c≤ L a b+5) :
    GridSpan a b c (expected a b c) := by
  by_cases h : deficit a b c≤ L a b+4
  · exact strict_through_fourth H h
  exact fifth H (by omega)

theorem inclusive_through_fifth (H : Inclusive a b c) (hE : deficit a b c≤ L a b+5) :
    GridSpan a b c (expected a b c) := by
  rcases inclusive_cases H with hs|hc
  · exact strict_through_fifth hs hE
  exact Boundary.boundary_grid H.first H.ordered₁ hc

theorem exact_iff_above_fifth :
    H3Exact ↔ ∀ a b c, Strict a b c → L a b+5< deficit a b c →
      GridSpan a b c (expected a b c) := by
  refine ⟨fun h a b c hs _ => exact_iff_grid.mp h a b c hs, ?_⟩
  intro h
  apply exact_iff_grid.mpr
  intro a b c hs
  by_cases hd : deficit a b c ≤ L a b+5
  · exact strict_through_fifth hs hd
  exact h a b c hs (by omega)

#print axioms fifth
#print axioms strict_through_fifth
#print axioms inclusive_through_fifth
#print axioms exact_iff_above_fifth
end RectangularH3.AxisGraph.Many
