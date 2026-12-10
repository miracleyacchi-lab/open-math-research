import Mathlib

/- Report-only arithmetic draft. Not compiled or imported. -/
namespace Erdos1052MovingModulusDraft

def phaseRank (x : ℕ) : ℕ :=
  if x = 4 then 0 else if x = 1 then 1 else if x = 2 then 2 else 3

theorem phase_nondecreasing (x y : ℕ)
    (hx0 : 1 ≤ x) (hx1 : x ≤ 4) (hy0 : 1 ≤ y) (hy1 : y ≤ 4)
    (h : (y + 1) % 5 = (2*x) % 5 ∨ (y + 1) % 5 = (3*x) % 5) :
    phaseRank x ≤ phaseRank y := by
  interval_cases x <;> interval_cases y <;> norm_num [phaseRank] at *

theorem phase_B_strict_before_three (x y : ℕ)
    (hx0 : 1 ≤ x) (hx1 : x ≤ 4) (hy0 : 1 ≤ y) (hy1 : y ≤ 4)
    (hx3 : x ≠ 3) (h : (y+1)%5 = (3*x)%5) :
    phaseRank x < phaseRank y := by
  interval_cases x <;> interval_cases y <;> norm_num [phaseRank] at *

theorem nonzero_residue_decrement (q x y : ℕ)
    (hx : x < q) (hy : y < q) (hx0 : 0 < x) (hy0 : 0 < y)
    (h : (y+1)%q = x) : y+1 = x := by
  by_cases he : y+1 = q
  · rw [he, Nat.mod_self] at h
    omega
  · calc
      y+1 = (y+1)%q := (Nat.mod_eq_of_lt (by omega)).symm
      _ = x := h

#print axioms phase_nondecreasing
#print axioms phase_B_strict_before_three
#print axioms nonzero_residue_decrement

end Erdos1052MovingModulusDraft
