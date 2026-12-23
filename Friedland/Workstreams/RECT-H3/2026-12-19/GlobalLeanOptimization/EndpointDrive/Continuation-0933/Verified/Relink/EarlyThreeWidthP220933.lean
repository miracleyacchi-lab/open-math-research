import EarlyShortScope0058
namespace RectangularH3.Backwards107

/-- For the first three positive early diagonals, the nonzero rounding
correction forces a quadratic width bound in the actual cumulative scope.
The argument does not drop any ancestor Cap. -/
theorem p22_positive_early_three_width0933 {a b t : ℕ}
    (hs : Strict a b (a+b-2+t)) (ha : 8≤a) (hb : 14≤b)
    (ht : 1≤t) (ht' : t≤3)
    (hp : scopeAfterOddSevenT42333 a b (a+b-2+t)) :
    b≤3*(a*a) := by
  have h := early_short_residual0058 hs ha hb ht ht' hp
  let p := a*(2*b+t)
  let d := 4-(4*((p+3)/4)-p)
  let D := a+b+(a+b-2+t)-2
  have hd : 1≤d := by dsimp [d]; omega
  have h' : d*D≤a*t*(2*a-4+t) := h
  have hD : 2*b≤D := by dsimp [D]; omega
  have hmul : D≤d*D := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right D hd
  have hr : a*t*(2*a-4+t)≤a*3*(2*a) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left a ht') (by omega)
  have hr' : a*3*(2*a)=6*(a*a) := by ring
  omega


#print axioms p22_positive_early_three_width0933
end RectangularH3.Backwards107
