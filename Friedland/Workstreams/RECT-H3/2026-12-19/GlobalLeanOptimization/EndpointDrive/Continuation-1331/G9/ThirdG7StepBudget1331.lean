import Lean.Elab.Tactic.Omega

namespace RectangularH3.ThirdG9

/-- G7 §1: once prior selected centres have ranks p,q, their lift coordinates
are p+q and the residual dual spaces both have dimension k. Keep the exact
parameter count in each of the five relevant cases. -/
theorem g7_step_exact_budget (r p q k : Nat) (hk : p+q+k = r) :
    (2*r - (p+q) = p+q+2*k) ∧
    (2*r - (p+q+k) = r) ∧
    (0 < k → 2*r - (p+q+(2*k-1)) = p+q+1) ∧
    (k = 0 → 2*r - (p+q) = p+q) ∧
    (0 < k → p+q+k ≤ p+q+(2*k-1)) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

#print axioms g7_step_exact_budget
end RectangularH3.ThirdG9
