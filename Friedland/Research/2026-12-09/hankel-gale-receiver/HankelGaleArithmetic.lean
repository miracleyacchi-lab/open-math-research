import Mathlib

namespace ResearchVerification.Friedland.HankelGaleArithmetic

/-- Conversion of the full-block Gale receiver budget, over integers. -/
theorem budget_iff (a t p c q : ℤ) :
    p * (c + p) ≤ t * (q + (a - 1) * p) ↔
    p * (c - ((a - 1) * t - p)) ≤ q * t := by
  constructor <;> intro h <;> nlinarith

/-- Exact ceiling slack, once the rank and width deficits are substituted. -/
theorem slack_identity (a b c p : ℤ) :
    let r := (a - 1) * b - p
    let q := r - c
    r * (a + b + c - 2) - a * b * c =
      b * (q + (a - 1) * (a - 2)) - p * (c + a - 2) := by
  dsimp
  ring

/-- Bivariate single-root swap. This algebraic identity is used in the rank-one basis proof. -/
theorem root_swap {R : Type*} [CommRing R] (s z l m X Y : R) :
    ((s - m) * X) * ((z - l) * Y) - ((s - l) * X) * ((z - m) * Y) =
      (m - l) * (s - z) * X * Y := by
  ring

end ResearchVerification.Friedland.HankelGaleArithmetic
