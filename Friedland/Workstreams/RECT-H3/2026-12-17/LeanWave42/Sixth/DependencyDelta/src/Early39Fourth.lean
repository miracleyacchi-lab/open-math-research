import Early39Boundary
import Early39AllThird
import BinaryScope4_4
import BinaryScope4_7
import BinaryScope4_8
import BinaryScope5_6
import BinaryScope5_7
import BinaryScope6_6

/-!
E = L+4, no width, slack or parity conditions.
The nontrivial case has L ≡ 3 (mod 4). A prefix exchange costs
6 labels in a full 4-row period, 20 in a two-row tail, and 10
in a three-row tail. The remaining small axis pairs are covered
by their previously verified, all-third-axis binary theorems.
-/
namespace RectangularH3.AxisGraph.Many
open Binary
variable {a b c : ℕ}

private theorem fourth_large (H : Strict a b c) (hE : deficit a b c=L a b+4)
    (hL : 12≤ L a b) (hs : L a b % 4 ≠ 0) :
    GridSpan a b c (expected a b c) := by
  let q := L a b/4
  have hq : 3≤ q := by unfold q;omega
  have hR : 3*L a b ≤ expected a b c+12 := by
    have ha := H.first
    have hb := H.ordered₁
    have hz : a*b+16=(a-4)*(b-4)+4*(a+b) := by
      conv_lhs => rw [show a=a-4+4 by omega,show b=b-4+4 by omega]
      rw [show a+b=(a-4)+(b-4)+8 by omega]
      ring
    unfold deficit L at *
    omega
  have hcell : L a b=4*q+1 ∨ L a b=4*q+2 ∨ L a b=4*q+3 := by unfold q;omega
  rcases hcell with h|h|h
  · exact Pivot.strict_pivot H hE (by decide) hq h
  · apply strict_many H hE (by decide) (le_refl 2) (by decide) hq (by omega)
      (by omega : 1≤ q) h (by decide : 0<2) (by decide) (by decide) rfl
    rw [show Nat.choose (2*2) 2=6 by decide]
    omega
  apply exact_boundary H hE (by decide) (by decide : 2≤3) (by decide) hq (by omega)
    (by omega : 3≤ q) h (by decide : 0<4) (by decide) le_rfl rfl
  · rw [show toll 4=6 by decide]
    omega
  · let j := (expected a b c-c)%4
    change 0< j*3/4 → j*(q+1)+j*3/4+toll (j*3-(j*3/4-1)*4) ≤ expected a b c+1
    intro hv
    have hh : j=2 ∨ j=3 := by unfold j at *;omega
    rcases hh with hx|hx
    · rw [hx,show toll (2*3-(2*3/4-1)*4)=20 by decide]
      omega
    · rw [hx,show toll (3*3-(3*3/4-1)*4)=10 by decide]
      omega

theorem fourth (H : Strict a b c) (hE : deficit a b c=L a b+4) :
    GridSpan a b c (expected a b c) := by
  have ha := H.first
  have hb := H.ordered₁
  by_cases hz : L a b%4=0
  · exact strict_dvd H (by decide) hE (by unfold L;omega) (Nat.dvd_of_mod_eq_zero hz)
  by_cases hw : 12≤ L a b
  · exact fourth_large H hE hw hz
  have h : (a=4 ∧ b=4) ∨ (a=4 ∧ b=5) ∨ (a=4 ∧ b=7) ∨ (a=4 ∧ b=8) ∨
      (a=4 ∧ b=9) ∨ (a=5 ∧ b=6) ∨ (a=5 ∧ b=7) ∨ (a=5 ∧ b=8) ∨
      (a=6 ∧ b=6) ∨ (a=6 ∧ b=7) := by
    unfold L at hw hz
    omega
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact all_grid_4_4 H
  · exact all_grid_4_5 H
  · exact all_grid_4_7 H
  · exact all_grid_4_8 H
  · exact all_grid_4_9 H
  · exact all_grid_5_6 H
  · exact all_grid_5_7 H
  · exact all_grid_5_8 H
  · exact all_grid_6_6 H
  · exact all_grid_6_7 H

theorem strict_through_fourth (H : Strict a b c) (hE : deficit a b c≤ L a b+4) :
    GridSpan a b c (expected a b c) := by
  by_cases h : deficit a b c≤ L a b+3
  · exact strict_through_third H h
  exact fourth H (by omega)

theorem inclusive_through_fourth (H : Inclusive a b c) (hE : deficit a b c≤ L a b+4) :
    GridSpan a b c (expected a b c) := by
  rcases inclusive_cases H with hs|hc
  · exact strict_through_fourth hs hE
  exact Boundary.boundary_grid H.first H.ordered₁ hc

theorem exact_iff_above_fourth :
    H3Exact ↔ ∀ a b c, Strict a b c → L a b+4< deficit a b c →
      GridSpan a b c (expected a b c) := by
  refine ⟨fun h a b c hs _ => exact_iff_grid.mp h a b c hs, ?_⟩
  intro h
  apply exact_iff_grid.mpr
  intro a b c hs
  by_cases hd : deficit a b c ≤ L a b+4
  · exact strict_through_fourth hs hd
  exact h a b c hs (by omega)

#print axioms fourth
#print axioms strict_through_fourth
#print axioms inclusive_through_fourth
#print axioms exact_iff_above_fourth
end RectangularH3.AxisGraph.Many
