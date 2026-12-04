import Mathlib

namespace ResearchVerification.Friedland.ExactCrossRankArithmetic

/-- Exact expected-rank budget for the new boundary family. Geometry is not formalized here. -/
theorem family_slack (d : ℤ) :
    let a := 2*d*(d-1)+2
    let b := 2*d
    let c := 2*d^2+2
    let r := a*d+d
    r*(a+b+c-2)-a*b*c = 4*d^2-2*d := by
  dsimp
  ring

/-- The family uses the expected ceiling, not the next integer rank. -/
theorem family_slack_interval (d : ℤ) (hd : 4 ≤ d) :
    0 ≤ 4*d^2-2*d ∧ 4*d^2-2*d < 4*d^2+2 := by
  constructor
  · nlinarith [sq_nonneg (d - 1)]
  · nlinarith

/-- Repeated-line tangent losses are minimized by balancing group sizes. -/
theorem balance_exchange (x y : ℤ) (h : y + 2 ≤ x) :
    (x-1)*(x-2)+(y+1)*y < x*(x-1)+y*(y-1) := by
  nlinarith

/-- The former c-4 bound loses two dimensions for the boundary family. -/
theorem family_cross_budget (d : ℤ) :
    d*(2*d-1)+d = 2*d^2 ∧
    (2*d^2+2)-4 = 2*d^2-2 := by
  constructor <;> ring

#print axioms family_slack
#print axioms family_slack_interval
#print axioms balance_exchange
#print axioms family_cross_budget

end ResearchVerification.Friedland.ExactCrossRankArithmetic
