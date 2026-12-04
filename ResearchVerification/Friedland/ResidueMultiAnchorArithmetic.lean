import Mathlib

namespace ResearchVerification.Friedland.ResidueMultiAnchorArithmetic

/-- One-sided core with k missing V directions and D*k-1 additional graph lines. -/
theorem one_sided_budget (D e k B C : ℤ) (h : B + C = D*k-1) :
    D*(e-k+e*B)+e*(D*C)+D*k = D*k*D*e := by
  calc
    D*(e-k+e*B)+e*(D*C)+D*k = D*e*(1+B+C) := by ring
    _ = D*k*D*e := by rw [show 1+B+C = D*k by linarith]; ring

/-- All residue classes are compatible with the total perfect budget. -/
theorem residue_budget (D e k l T : ℤ) :
    let a := 2+D*k+e*l+T*D*e
    D*(e*(a-T)-k)+e*(-l) = a*(D*e-1)+2 := by
  dsimp
  ring

/-- Exact local dimension slack with s shared triples and h mixed graph lines. -/
theorem multi_anchor_slack (D e p q h t s : ℤ) :
    D*(p+t*e)+e*(q+(h-t)*D)+s*h-(h+2)*D*e =
      s*h-(D*(e-p)+e*(D-q)) := by ring

/-- Mixed graph systems have precisely the new-slice equation count. -/
theorem mixed_graph_new_slice (D e h t : ℤ) :
    (t*e)*D+((h-t)*D)*e = h*D*e := by ring

/-- Balanced majority group sizes sum to the given two budgets. -/
theorem mixed_group_size_sum (g k l : ℤ) :
    (g-l)*(k+1)+l*(k+2) = g*k+l+g := by ring

#print axioms one_sided_budget
#print axioms residue_budget
#print axioms multi_anchor_slack
#print axioms mixed_graph_new_slice
#print axioms mixed_group_size_sum

end ResearchVerification.Friedland.ResidueMultiAnchorArithmetic
