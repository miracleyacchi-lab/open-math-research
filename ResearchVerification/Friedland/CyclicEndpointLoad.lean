import Mathlib

namespace ResearchVerification
namespace Friedland.CyclicEndpointLoad

/-- Difference of cyclic potentials gives exact corrected load. -/
theorem corrected_load (d k s F0 F1 M : ℤ)
    (h : F1 - F0 = s - d * k) :
    s + (M - F1) - (M - F0) = d * k := by
  linarith

/-- The raw local equation budget for a uniformly marked row. -/
theorem row_deficit (a b c d H : ℤ) (hb : b = d + H) :
    b * c - (d * c + H * d + (a - 1) * d + d * (d - 1)) =
      H * c - d * (a + b - 2) := by
  rw [hb]
  ring

/-- An arbitrary positive remainder in the cyclic endpoint construction. -/
theorem family_deficit (d q t : ℤ) :
    let H := d * q + 1
    let b := d + H
    let a := H * t + q ^ 2 - b + 2
    let c := d * t + q
    H * c - d * (a + b - 2) = q := by
  dsimp
  ring

/-- The strict lower side of the expected-ceiling window in the family. -/
theorem family_window (d q t : ℤ) :
    let H := d * q + 1
    let b := d + H
    let a := H * t + q ^ 2 - b + 2
    let c := d * t + q
    a - (q - 1) * (b + c - 2) = (d + 1) * t - q * (b - 3) := by
  dsimp
  ring

/-- Exact ceiling inequalities; the geometric span construction is separate. -/
theorem expected_window (a b c d q H : ℤ) (hb : b = d + H)
    (hd : H * c - d * (a + b - 2) = q)
    (ha : a > (q - 1) * (b + c - 2)) (hs : 0 ≤ b + c - 2)
    (hq : 0 ≤ q) :
    (a * d + q - 1) * (a + b + c - 2) < a * b * c ∧
      a * b * c ≤ (a * d + q) * (a + b + c - 2) := by
  have hp : a * b * c - a * d * (a + b + c - 2) = a * q := by
    calc
      _ = a * (H * c - d * (a + b - 2)) := by rw [hb]; ring
      _ = _ := by rw [hd]
  have hl : a * b * c - (a * d + q - 1) * (a + b + c - 2) =
      a - (q - 1) * (b + c - 2) := by
    calc
      _ = (a * b * c - a * d * (a + b + c - 2)) -
        (q - 1) * (a + b + c - 2) := by ring
      _ = _ := by rw [hp]; ring
  have hu : (a * d + q) * (a + b + c - 2) - a * b * c =
      q * (b + c - 2) := by
    calc
      _ = q * (a + b + c - 2) -
        (a * b * c - a * d * (a + b + c - 2)) := by ring
      _ = _ := by rw [hp]; ring
  constructor
  · linarith
  · linarith [mul_nonneg hq hs]

end Friedland.CyclicEndpointLoad
end ResearchVerification
