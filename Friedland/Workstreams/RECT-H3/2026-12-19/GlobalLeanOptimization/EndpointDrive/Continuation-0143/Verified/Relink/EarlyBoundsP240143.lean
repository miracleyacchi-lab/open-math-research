import EvenSmallShortCut0058
import EarlyShortScope0058
import EarlyBoundsArithmetic0143
namespace RectangularH3.Backwards107

/-- Finite b bound for each a and each early t after the actual P24 cut. -/
theorem early_p24_width_bound0143 {a b t : ℕ} (hs : Strict a b (a+b-2+t))
    (ha : 8≤a) (hb : 14≤b) (ht : 1≤t) (ht' : t≤3)
    (hp : scopeAfterEvenSmallShort0058 a b (a+b-2+t)) :
    b ≤ (a*t*(2*a-4+t)/earlyDelta0143 a b t+4-2*a-t)/2 := by
  have h := early_short_residual0058 hs ha hb ht ht' hp.1.1
  rw [earlyDelta_eq0143] at h
  exact early_width_bound_arith0143 hs.first h

theorem early_p24_two_width_bound0143 {a b : ℕ} (hs : Strict a b (a+b-2+2))
    (ha : 8≤a) (hb : 14≤b)
    (hp : scopeAfterEvenSmallShort0058 a b (a+b-2+2)) :
    b ≤ if a%2=0 ∨ b%2=1 then (a-1)*(a-2)/2 else (a-1)*(a-1) := by
  have h := early_short_residual0058 hs ha hb (by decide) (by decide) hp.1.1
  rw [earlyDelta_eq0143] at h
  exact early_two_width_bound_arith0143 hs.first h

#print axioms early_p24_width_bound0143
#print axioms early_p24_two_width_bound0143
end RectangularH3.Backwards107
