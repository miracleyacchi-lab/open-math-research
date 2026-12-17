import SliceLift
import Plateau

/-!
# Entire upper boundary and the strict terminal critical plateau

This module proves the actual expected-rank grid conclusion, not only
the ceiling identity. The strict official domain ends before the endpoint;
the terminal plateau also contains strict formats when it is wide enough.
-/

namespace RectangularH3.Boundary

variable {a b c : ℕ}

theorem product_split (ha : 4 ≤ a) (hb : a ≤ b) :
    a*b = Upper a b + L a b + 1 := by
  have h : a*b = (a-1)*(b-1) + (a-1) + (b-1) + 1 := by
    calc
      a*b = ((a-1)+1)*((b-1)+1) := congrArg₂ (· * ·) (by omega) (by omega)
      _ = _ := by ring
  unfold Upper L
  omega

theorem terminal_span (ha : 4 ≤ a) (hb : a ≤ b) (hc : c ≤ Upper a b)
    (hE : deficit a b c ≤ L a b) : SpanAt a b c := by
  have hsplit := product_split ha hb
  unfold deficit at hE
  have hmax : Upper a b + 1 ≤ expected a b c := by omega
  apply rectangular_slices (t := 1) (by omega) (by omega)
  · rw [Nat.mul_one]
    omega
  · change Upper a b ≤ expected a b c - 1
    omega

theorem boundary_span (ha : 4 ≤ a) (hb : a ≤ b) (hc : c = Upper a b) :
    SpanAt a b c := by
  apply terminal_span ha hb hc.le
  unfold deficit
  rw [inclusive_expected ha hb hc]
  have := product_split ha hb
  omega

theorem boundary_grid (ha : 4 ≤ a) (hb : a ≤ b) (hc : c = Upper a b) :
    GridSpan a b c (expected a b c) := grid_of_complex (boundary_span ha hb hc)

theorem strict_terminal_grid (h : Strict a b c) (hE : deficit a b c ≤ L a b) :
    GridSpan a b c (expected a b c) :=
  grid_of_complex (terminal_span h.first h.ordered₁ h.upper.le hE)

/-- The full terminal plateau has a test involving only a,b,c.
No determinant, membership computation, or ceiling evaluation is required
at any individual point of the interval. -/
theorem terminal_iff (ha : 4 ≤ a) (hb : a ≤ b) :
    deficit a b c ≤ L a b ↔ Upper a b * L a b < (L a b + 1)*c := by
  have hsplit := product_split ha hb
  have hden : a+b+c-2 = L a b+c := by unfold L; omega
  have hd : 0 < L a b+c := by unfold L; omega
  have hprod : a*b*c = Upper a b*c + (L a b + 1)*c := by
    rw [hsplit]
    ring
  have hceil : expected a b c ≤ Upper a b ↔
      a*b*c ≤ (L a b+c)*Upper a b := by
    unfold expected
    rw [hden]
    exact _root_.ceilDiv_le_iff_le_mul hd
  rw [Nat.mul_comm (L a b+c), Nat.mul_add] at hceil
  unfold deficit
  omega

theorem strict_terminal_by_product (h : Strict a b c)
    (hi : Upper a b * L a b < (L a b + 1)*c) :
    GridSpan a b c (expected a b c) :=
  strict_terminal_grid h ((terminal_iff h.first h.ordered₁).mpr hi)

/-- The only extra input needed to enlarge strict H3 to the inclusive
domain is now a proved theorem. -/
theorem inclusive_of_exact (he : H3Exact) (h : Inclusive a b c) :
    GridSpan a b c (expected a b c) := by
  rcases inclusive_cases h with hs|hc
  · exact exact_iff_grid.mp he a b c hs
  · exact boundary_grid h.first h.ordered₁ hc

/-- In the remaining strict problem the deficit may be required to exceed L. -/
theorem exact_iff_off_terminal : H3Exact ↔
    ∀ a b c : ℕ, Strict a b c → L a b < deficit a b c →
      GridSpan a b c (expected a b c) := by
  constructor
  · exact fun he a b c hs _ => exact_iff_grid.mp he a b c hs
  intro h
  apply exact_iff_grid.mpr
  intro a b c hs
  rcases le_or_gt (deficit a b c) (L a b) with hle|hgt
  · exact strict_terminal_grid hs hle
  · exact h a b c hs hgt

#print axioms boundary_span
#print axioms boundary_grid
#print axioms strict_terminal_grid
#print axioms terminal_iff
#print axioms strict_terminal_by_product
#print axioms inclusive_of_exact
#print axioms exact_iff_off_terminal

end RectangularH3.Boundary
