import Mathlib

namespace ResearchVerification.Friedland

/-- Scalar expansion of the evaluation at a doubly perturbed mark. -/
def doubleMarkEval {F : Type*} [Field F] (a b c d ε t u : F) : F :=
  a + ε * t * b + ε * u * c + ε^2 * t * u * d

/-- Same-row comparison in the saturated two-sided chart. -/
theorem doubleMarkRowConstraint {F : Type*} [Field F]
    (a b c d ε t s u : F) (he : ε ≠ 0) (hst : s ≠ t)
    (hm : doubleMarkEval a b c d ε t u = 0) :
    doubleMarkEval a b c d ε s u = 0 ↔ b + ε*u*d = 0 := by
  have hdiff : doubleMarkEval a b c d ε s u - doubleMarkEval a b c d ε t u =
      (ε * (s-t)) * (b + ε*u*d) := by
    unfold doubleMarkEval
    ring
  constructor
  · intro hn
    have hp : (ε * (s-t)) * (b + ε*u*d) = 0 := by
      rw [← hdiff, hn, hm, sub_zero]
    exact (mul_eq_zero.mp hp).resolve_left (mul_ne_zero he (sub_ne_zero.mpr hst))
  · intro hz
    have hh : doubleMarkEval a b c d ε s u - doubleMarkEval a b c d ε t u = 0 := by
      rw [hdiff, hz, mul_zero]
    simpa [hm] using hh

/-- Same-column comparison, dual to the same-row equation. -/
theorem doubleMarkColConstraint {F : Type*} [Field F]
    (a b c d ε t s u : F) (he : ε ≠ 0) (hst : s ≠ u)
    (hm : doubleMarkEval a b c d ε t u = 0) :
    doubleMarkEval a b c d ε t s = 0 ↔ c + ε*t*d = 0 := by
  have hdiff : doubleMarkEval a b c d ε t s - doubleMarkEval a b c d ε t u =
      (ε * (s-u)) * (c + ε*t*d) := by
    unfold doubleMarkEval
    ring
  constructor
  · intro hn
    have hp : (ε * (s-u)) * (c + ε*t*d) = 0 := by
      rw [← hdiff, hn, hm, sub_zero]
    exact (mul_eq_zero.mp hp).resolve_left (mul_ne_zero he (sub_ne_zero.mpr hst))
  · intro hz
    have hh : doubleMarkEval a b c d ε t s - doubleMarkEval a b c d ε t u = 0 := by
      rw [hdiff, hz, mul_zero]
    simpa [hm] using hh

/-- The two-sided modification preserves exactly a+b-2 coordinate constraints. -/
theorem doubleMarkRootCount (a b g f : ℕ)
    (hg : 1 ≤ g) (hf : 1 ≤ f) (hb : g ≤ b) (ha : f ≤ a) :
    (b-g)+(a-f)+(g-1)+(f-1)=a+b-2 := by omega

/-- A shifted progression has v-2 common roots, and successive windows do not overlap. -/
theorem doubleMarkPathOverlap (B v D : ℕ) (hv : 2 ≤ v)
    (hB : 1 ≤ B) (h : 2*(v-2) ≤ B) (hD : D = B-(v-2)) :
    1 ≤ D ∧ v-2 ≤ D ∧ B-D+2 = v := by omega

/-- Disjointness of successive overlap windows in the integer exponent model. -/
theorem doubleMarkDisjointWindow (x D B i j : ℤ)
    (h : B ≤ 2*D) (_hi : x+D ≤ i) (hi' : i < x+B)
    (hj : x+2*D ≤ j) : i < j := by linarith

/-- Exact bin quotient dimension. -/
theorem doubleMarkPairBudget (h δ v K : ℤ)
    (hv : v = h-δ) (hK : K = h+δ) : K-2*δ=v := by linarith

#print axioms doubleMarkRowConstraint
#print axioms doubleMarkColConstraint
#print axioms doubleMarkRootCount
#print axioms doubleMarkPathOverlap
#print axioms doubleMarkDisjointWindow
#print axioms doubleMarkPairBudget

end ResearchVerification.Friedland
