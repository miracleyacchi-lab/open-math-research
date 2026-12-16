import Mathlib.Tactic.Ring

namespace RectangularH3.MatchingCaseThree

/-- All signed dimensions in the case-three receiver chart. The identity
retains its meaning even when the exterior has dimension zero. -/
theorem exterior_budget_identity (k s q c r : ℤ) :
    (r-(q+1)*k)-s*(c-(q+1)*k) =
      q*k*(s-1) - (s*(c-k)-(r-k)) := by ring

/-- The case-three bound on F pays for every selected outside label, after
paying for a full complement basis. No divisibility of the budget is used. -/
theorem exterior_budget_bound (k s q c r F e : ℤ)
    (hF : F = s*(c-k)-(r-k)) (he : e = q*(s-1)-(k-1))
    (h : F ≤ k*(k-1)) :
    k*e ≤ (r-(q+1)*k)-s*(c-(q+1)*k) := by
  rw [exterior_budget_identity,← hF,he]
  have H : k*(q*(s-1)-(k-1)) = q*k*(s-1)-k*(k-1) := by ring
  rw [H]
  omega

#print axioms exterior_budget_identity
#print axioms exterior_budget_bound
end RectangularH3.MatchingCaseThree
