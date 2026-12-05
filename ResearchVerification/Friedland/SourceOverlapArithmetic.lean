import Mathlib

namespace ResearchVerification.Friedland

/-- A shared pivot row recovers its lost marked scalar equation by division. -/
theorem sharedSourceScalarRecovery {K : Type*} [Field K]
    (x z ε l μ : K) (h : x + ε * l * z = 0) :
    x + ε * μ * z = ε * (μ - l) * z := by
  calc
    x + ε * μ * z = (x + ε * l * z) + ε * (μ - l) * z := by ring
    _ = ε * (μ - l) * z := by rw [h, zero_add]

/-- Number of scalar variables in a k-cell star packet. -/
theorem sharedSourcePacketCount (k : ℤ) :
    k * k - (k - 1) = k * (k - 1) + 1 := by ring

/-- Exact local demand and cross capacity identity for two group sizes. -/
theorem sharedSourceBudget (a b c r n p q m : ℤ)
    (hc : c = (p + q) * n) (hr : r = ((p + q) * m + q) * n) :
    n * (p * m * (m - 1) + q * m * (m + 1) -
      (p * ((a - m) * (b - m) - (r - m)) +
       q * ((a - m - 1) * (b - m - 1) - (r - m - 1)))) =
      r * (a + b + c - 2) - a * b * c := by
  subst c
  subst r
  ring

/-- Odd-parameter near-cubic family, using v = 2w+3 to avoid division. -/
theorem sharedSourceNearCubic (w : ℤ) :
    let m := 2*w^2 + 6*w + 4
    let a := 6*w^2 + 19*w + 15
    let c := 6*w^2 + 22*w + 22
    let r := (2*m+1)*(3*w^2+11*w+11)
    r*(2*a+c-2)=a*a*c ∧
    a=3*m+w+3 ∧
    c=2*(3*w^2+11*w+11) ∧
    (a-m-1)^2-(r-m-1)=4*w^4+24*w^3+48*w^2+35*w+6 ∧
    2*(4*m+2-a)-m=2*w^2+4*w+2 := by
  dsimp
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

end ResearchVerification.Friedland
