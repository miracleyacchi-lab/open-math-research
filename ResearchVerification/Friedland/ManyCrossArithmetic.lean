import Mathlib

namespace ResearchVerification.Friedland

def manyCrossPrimary (a b r t : ℤ) : ℤ :=
  (a - t) * (b - t) - (r - t)

/-- The exact primary budget for two adjacent group sizes. -/
theorem manyCross_budget (a b c r z p q : ℤ)
    (hc : p + q = c) (hr : p * (z - 1) + q * z = r) :
    p * manyCrossPrimary a b r (z - 1) + q * manyCrossPrimary a b r z +
        (r * (a + b + c - 2) - a * b * c) =
      p * (z - 1) * (z - 2) + q * z * (z - 1) := by
  unfold manyCrossPrimary
  linear_combination (a * b - r) * hc - (a + b - 2) * hr

/-- In the unit-normal family the ambient matrix dimension is n times delta. -/
theorem manyCross_family_product (z v : ℤ) :
    let n := z * v
    let a := z * (n + 1)
    let b := z * n ^ 2 - n + v
    let delta := (n + 1) * (z ^ 2 * n - z + 1)
    a * b = n * delta := by
  dsimp
  ring

theorem manyCross_family_delta (z v : ℤ) :
    let n := z * v
    let a := z * (n + 1)
    let b := z * n ^ 2 - n + v
    let delta := (n + 1) * (z ^ 2 * n - z + 1)
    delta = z * (a + b - 2) - z * (z - 1) + 1 := by
  dsimp
  ring

theorem manyCross_family_primary (z v : ℤ) :
    let n := z * v
    let a := z * (n + 1)
    let b := z * n ^ 2 - n + v
    let r := (n - 1) * (n + 1) * (z ^ 2 * n - z + 1)
    manyCrossPrimary a b r z = 1 ∧
      manyCrossPrimary a b r (z - 1) = a + b - 2 * z + 1 := by
  dsimp [manyCrossPrimary]
  constructor
  · ring
  · ring

theorem manyCross_family_divisibility (z w : ℤ) :
    let cap := z * (z - 1)
    let v := z - 1 + cap * w
    let n := z * v
    let a := z * (n + 1)
    let b := z * n ^ 2 - n + v
    a + b - 2 * z + 1 =
      cap * (z * cap * (1 + z * w) ^ 2 + z * (1 + z * w) - 1 - (z - 1) * w) := by
  dsimp
  ring

/-- Pure-large runs and clusters containing small sources cannot meet this quota. -/
theorem manyCross_bounded_cluster_obstruction (p q cap tail extra : ℤ)
    (hp : 0 ≤ p) (he : 0 ≤ extra) (ht : tail + extra ≤ cap)
    (hq : (p + 1) * cap < q) :
    (p + 1) * tail + extra * p < q := by
  have h := mul_le_mul_of_nonneg_left ht (show 0 ≤ p + 1 by omega)
  nlinarith

end ResearchVerification.Friedland
