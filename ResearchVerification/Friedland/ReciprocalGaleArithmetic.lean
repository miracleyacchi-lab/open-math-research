import Mathlib

namespace ResearchVerification.Friedland

-- The scalar budget behind pairing two reciprocal Gale blocks.
theorem reciprocal_gale_balance (s c h x y : ℕ) :
    ((s + 1) * x + s * y) * (c + h) + y * c =
      (x + y) * (s * (c + h) + c) + x * h := by
  ring

theorem reciprocal_gale_pair_counts (s x y z : ℕ) (hx : z ≤ x) (hy : z ≤ y) :
    (s + 1) * (x - z) + s * (y - z) + (2 * s + 1) * z =
      (s + 1) * x + s * y ∧ (x - z) + (y - z) + 2 * z = x + y := by
  have hx' : x - z + z = x := Nat.sub_add_cancel hx
  have hy' : y - z + z = y := Nat.sub_add_cancel hy
  constructor
  · calc
      _ = (s + 1) * ((x - z) + z) + s * ((y - z) + z) := by ring
      _ = _ := by rw [hx', hy']
  · omega

theorem reciprocal_gale_pair_loss (x z h : ℕ) (hz : z ≤ x) (hh : 1 ≤ h) :
    (x - z) * h + z * (h - 1) + z = x * h := by
  have hx : x - z + z = x := Nat.sub_add_cancel hz
  have h1 : h - 1 + 1 = h := Nat.sub_add_cancel hh
  calc
    _ = (x - z) * h + z * (h - 1 + 1) := by ring
    _ = (x - z + z) * h := by rw [h1]; ring
    _ = _ := by rw [hx]

end ResearchVerification.Friedland

#print axioms ResearchVerification.Friedland.reciprocal_gale_balance
#print axioms ResearchVerification.Friedland.reciprocal_gale_pair_counts
#print axioms ResearchVerification.Friedland.reciprocal_gale_pair_loss
