import Std

namespace Erdos1052.PathCofactors

/-- One descending step preserves the affine path identity. -/
theorem descend {Y K T z m p : Nat}
    (eq : Y+T = K*z) (edge : z+1=m*p) :
    Y+(T+K) = (K*m)*p := by
  calc
    Y+(T+K) = (Y+T)+K := by omega
    _ = K*(z+1) := by rw [eq, Nat.mul_add, Nat.mul_one]
    _ = (K*m)*p := by rw [edge, Nat.mul_assoc]

theorem intercept_lt {K T m : Nat} (old : T<K) (large : 2≤m) :
    T+K < K*m := by
  have bound := Nat.mul_le_mul_left K large
  omega

/-- A subtraction-free version of the two-charge determinant. -/
theorem determinant {S A B Q x t : Nat}
    (first : S*A=t*x+Q) (second : A+B+1=Q*x) :
    S*Q*A = t*(A+B+1)+Q*Q := by
  calc
    S*Q*A = Q*(S*A) := by ac_rfl
    _ = Q*(t*x+Q) := by rw [first]
    _ = t*(Q*x)+Q*Q := by rw [Nat.mul_add]; ac_rfl
    _ = t*(A+B+1)+Q*Q := by rw [second]

/-- Every partial path coefficient K divides the small remainder at its
intercept T.  The suffix supplies A=K*a and B=T+K*b. -/
theorem partial_divisor {S A B Q t K T a b : Nat}
    (det : S*Q*A=t*(A+B+1)+Q*Q) (coef : A=K*a)
    (tail : B=T+K*b) :
    K ∣ Q*Q+t*(T+1) := by
  have id : K*(S*Q*a) = K*(t*a+t*b)+(Q*Q+t*(T+1)) := calc
    K*(S*Q*a) = S*Q*A := by rw [coef]; ac_rfl
    _ = t*(A+B+1)+Q*Q := det
    _ = K*(t*a+t*b)+(Q*Q+t*(T+1)) := by
      rw [coef, tail]
      simp only [Nat.mul_add]
      ac_rfl
  apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right K (t*a+t*b))).mpr
  exact ⟨S*Q*a, id.symm⟩

/-- The upper-path valuation at an ordinary vertex has a factor 2 in the
same multiplier. This rules out exponent 2d there once the multiplier is
strictly below 2*5^(2d). -/
theorem ancestral_charge {w d m : Nat}
    (supplied : 2*5^w ∣ m) (pos : 0<m) (cap : m<2*5^(2*d)) :
    w<2*d := by
  have le := Nat.le_of_dvd pos supplied
  by_cases ok : w<2*d
  · exact ok
  · have opposite := Nat.pow_le_pow_right (by decide : 0<5) (show 2*d≤w by omega)
    omega

#print axioms descend
#print axioms intercept_lt
#print axioms determinant
#print axioms partial_divisor
#print axioms ancestral_charge

end Erdos1052.PathCofactors
