import Early39Critical
import SecondCompleted
import BinaryScope4_5
import BinaryScope4_6
import BinaryScope4_9
import BinaryScope5_5
import BinaryScope5_8
import BinaryScope6_7

/-! The third excess is now a single unrestricted theorem. -/
namespace RectangularH3.AxisGraph.Many
open Binary
variable {a b c : ℕ}

/-- Exact third-excess theorem, including all six short exceptions.
This does not require any condition on the actual slack. -/
theorem third (H : Strict a b c) (hE : deficit a b c=L a b+3) :
    GridSpan a b c (expected a b c) := by
  have ha := H.first
  have hb := H.ordered₁
  have hl : 6≤L a b := by unfold L;omega
  by_cases h : 14≤L a b
  · apply long H hE (by decide) (by omega)
    rw [show bill 3=15 by decide]
    omega
  by_cases hz : L a b%3=0
  · exact strict_dvd H (by decide) hE (by omega) (Nat.dvd_of_mod_eq_zero hz)
  by_cases ho : L a b%3=1 ∧ 9≤L a b
  · exact Pivot.strict_pivot H hE (by decide) (by omega : 3≤L a b/3) (by omega)
  have hp : (a=4 ∧ b=5) ∨ (a=4 ∧ b=6) ∨ (a=4 ∧ b=9) ∨
      (a=5 ∧ b=5) ∨ (a=5 ∧ b=8) ∨ (a=6 ∧ b=7) := by
    unfold L at hz ho hl h
    omega
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact all_grid_4_5 H
  · exact all_grid_4_6 H
  · exact all_grid_4_9 H
  · exact all_grid_5_5 H
  · exact all_grid_5_8 H
  · exact all_grid_6_7 H

theorem strict_through_third (H : Strict a b c) (hE : deficit a b c≤L a b+3) :
    GridSpan a b c (expected a b c) := by
  by_cases h : deficit a b c≤L a b+2
  · exact Four.strict_through_second H h
  exact third H (by omega)

theorem inclusive_through_third (H : Inclusive a b c) (hE : deficit a b c≤L a b+3) :
    GridSpan a b c (expected a b c) := by
  rcases inclusive_cases H with hs|hc
  · exact strict_through_third hs hE
  exact Boundary.boundary_grid H.first H.ordered₁ hc

theorem exact_iff_above_third :
    H3Exact ↔ ∀ a b c, Strict a b c → L a b+3<deficit a b c →
      GridSpan a b c (expected a b c) := by
  refine ⟨fun h a b c hs _ => exact_iff_grid.mp h a b c hs, ?_⟩
  intro h
  apply exact_iff_grid.mpr
  intro a b c hs
  by_cases hd : deficit a b c ≤ L a b+3
  · exact strict_through_third hs hd
  exact h a b c hs (by omega)

#print axioms third
#print axioms strict_through_third
#print axioms inclusive_through_third
#print axioms exact_iff_above_third
end RectangularH3.AxisGraph.Many
