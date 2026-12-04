import Mathlib

namespace ResearchVerification.Friedland

/-- Difference in the two-quotient dimension polynomial. -/
theorem colorStarXDiff (a b r m j : ℤ) :
    ((a-m)*(b-m)-(r-m)) - ((a-m-j)*(b-m-j)-(r-m-j)) =
      j*(a+b-2*m-j-1) := by ring

/-- Removing active labels counts all directed crossings that touch them. -/
theorem colorStarCrossCount (m j : ℤ) :
    m*(m-1)-(m-j)*(m-j-1)=j*(2*m-j-1) := by ring

/-- Expansion of the largest-color bound. -/
theorem colorStarLargestLine (a b r l s : ℤ) :
    (a-l)*(b-l)+s*(a-l+b-l)+s*(s-1)-(r-l) =
      (a-(l-s))*(b-(l-s))-(r-(l-s)) := by ring

/-- Expansion of the total two-form budget, with receiver within-color sum z. -/
theorem colorStarTotalBudget (a b r t m z : ℤ) :
    2*(a-t-m)*(b-t-m)+(t+m)*(a-t-m+b-t-m)+t*(t-1)+z-2*(r-t-m) =
      ((a-t)*(b-t)-(r-t))+((a-m)*(b-m)-(r-m))-(m*(m-1)-z) := by ring

/-- Simplification of the partial block rank when its last bound is the receiver kernel. -/
theorem colorStarPartialRank (x y beta : ℤ) (_hx : 0 ≤ x) (_hb : 0 ≤ beta) :
    x + max 0 y - max 0 (max (x+y-beta) y) = min x (beta+max 0 (-y)) := by
  omega

/-- Two-stage injection: a quotient kills the earlier image and detects the later one. -/
theorem colorStarPairInjective {U V W Z : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
    (f : U →+ W) (g : V →+ W) (p : W →+ Z)
    (hf : Function.Injective f) (hg : Function.Injective (fun v => p (g v)))
    (hp : ∀ u, p (f u) = 0) :
    Function.Injective (fun q : U × V => f q.1 + g q.2) := by
  intro x y h
  have hz := congrArg p h
  simp only [map_add, hp, zero_add] at hz
  have hv : x.2 = y.2 := hg hz
  change f x.1 + g x.2 = f y.1 + g y.2 at h
  rw [hv] at h
  have hu : x.1 = y.1 := hf (add_right_cancel h)
  exact Prod.ext hu hv

#print axioms colorStarXDiff
#print axioms colorStarCrossCount
#print axioms colorStarLargestLine
#print axioms colorStarTotalBudget
#print axioms colorStarPartialRank
#print axioms colorStarPairInjective
end ResearchVerification.Friedland
