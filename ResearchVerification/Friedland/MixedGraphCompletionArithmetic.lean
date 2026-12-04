import Mathlib

namespace ResearchVerification.Friedland.MixedGraphCompletionArithmetic

/-- Exact budget after arbitrary extra-arm groups and mixed graph completion. -/
theorem mixed_cell_budget (D e g k : ℤ) :
    let a := D-g*e+2
    let p := 2*e-1+e*k
    let q := D*(D-g*e-k)+g
    a+D*p+e*q-2 = a*D*e := by
  dsimp
  ring

/-- Each mixed h-line extension has exactly the new-slice equation count. -/
theorem graph_extension_budget (D e h t : ℤ) :
    D*(t*e)+e*((h-t)*D)=h*D*e := by ring

/-- Counting the number of single and mixed graph lines after the core. -/
theorem completion_count (D e g k j : ℤ) :
    3+(D-1-g*e-k-j)+(k+j)=D-g*e+2 := by ring

#print axioms mixed_cell_budget
#print axioms graph_extension_budget
#print axioms completion_count

end ResearchVerification.Friedland.MixedGraphCompletionArithmetic
