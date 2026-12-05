import Mathlib

namespace ResearchVerification.Friedland.CrossGaleArithmetic

/-- The Gale normal budget is exactly the original tangent budget. -/
theorem normal_budget (a D e s B C d eta h : ℤ)
    (hd : d = D*e-s) (he : eta = d-D-e+2)
    (hh : h = s+B+C-a) :
    s*eta+B*(d-D)+C*(d-e)-h*d =
      a*D*e-s*(a+D+e-2)-B*D-C*e := by
  rw [he, hh, hd]
  ring

/-- At eta=1, the sum of the two mixed normal dimensions is d-1. -/
theorem mixed_pair_budget (D e d : ℤ) (hd : d = D+e-1) :
    (d-D)+(d-e) = d-1 := by omega

/-- Pair, extra and donor budgets give the expected rank at eta=1. -/
theorem repaired_rank (d h z E H W : ℤ)
    (hw : W = h*d-z+E+H) :
    h*d-z+min z (E+H) = min (h*d) W := by
  by_cases hc : z ≤ E+H
  · have hwle : h*d ≤ W := by linarith
    rw [min_eq_left hc, min_eq_left hwle]
    ring
  · have hc' : E+H ≤ z := by omega
    have hwle : W ≤ h*d := by linarith
    rw [min_eq_right hc', min_eq_right hwle]
    linarith

/-- The perfect local family has precisely the expected dimension budget. -/
theorem perfect_local_budget (D e s X Y h B C a : ℤ)
    (hs : s = (D-1)*(e-1))
    (hh : h = s+X*(e-1)+Y*(D-1))
    (hb : B = h+X) (hc : C = h+Y) (ha : a = s+h+X+Y) :
    a*D*e = D*(s+B)+e*(s+C)+(a-2)*s := by
  rw [ha, hb, hc, hh, hs]
  ring

#print axioms normal_budget
#print axioms mixed_pair_budget
#print axioms repaired_rank
#print axioms perfect_local_budget

end ResearchVerification.Friedland.CrossGaleArithmetic
