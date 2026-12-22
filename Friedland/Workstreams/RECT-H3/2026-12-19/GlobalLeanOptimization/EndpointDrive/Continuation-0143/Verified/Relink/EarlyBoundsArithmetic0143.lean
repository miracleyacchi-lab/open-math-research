import EarlyRoundingExact0058
namespace RectangularH3

/-- The factor multiplying D in the lower-rank error.  It depends only on
the two relevant residue classes, not on the magnitude of b. -/
def earlyDelta0143 (a b t : ℕ) : ℕ := (a*(2*(b%2)+t)+3)%4+1

theorem earlyDelta_eq0143 (a b t : ℕ) :
    4-(4*((a*(2*b+t)+3)/4)-a*(2*b+t))=earlyDelta0143 a b t := by
  let p := a*(2*b+t)
  let q := a*(2*(b%2)+t)
  have hb : b=2*(b/2)+b%2 := by omega
  have hP : p+3=(q+3)+(a*(b/2))*4 := by
    dsimp [p,q]
    conv_lhs => rw [show 2*b+t=4*(b/2)+(2*(b%2)+t) by omega]
    ring
  have hpq : (p+3)%4=(q+3)%4 := by rw [hP,Nat.add_mul_mod_self_right]
  change 4-(4*((p+3)/4)-p)=(q+3)%4+1
  omega

/-- Width bound accompanying the exact first-three diagonals residual. -/
theorem early_width_bound_arith0143 {a b t : ℕ} (ha : 4≤a)
    (h : earlyDelta0143 a b t * (a+b+(a+b-2+t)-2) ≤ a*t*(2*a-4+t)) :
    b ≤ (a*t*(2*a-4+t)/earlyDelta0143 a b t +4-2*a-t)/2 := by
  have hd : 0<earlyDelta0143 a b t := by unfold earlyDelta0143; omega
  have hD : a+b+(a+b-2+t)-2≤a*t*(2*a-4+t)/earlyDelta0143 a b t := by
    apply (Nat.le_div_iff_mul_le hd).2
    simpa only [Nat.mul_comm (a+b+(a+b-2+t)-2) (earlyDelta0143 a b t)] using h
  omega

/-- On t=2, the error multiplier is 4 except for odd a and even b,
where it is 2. -/
theorem earlyDelta_two0143 (a b : ℕ) :
    earlyDelta0143 a b 2 = if a%2=0 ∨ b%2=1 then 4 else 2 := by
  unfold earlyDelta0143
  have ha : a=2*(a/2)+a%2 := by omega
  by_cases hb : b%2=1
  · rw [hb,if_pos (Or.inr rfl)]
    norm_num
  · have hb0 : b%2=0 := by omega
    rw [hb0]
    by_cases hA : a%2=0
    · rw [if_pos (Or.inl hA)]
      norm_num
      omega
    · rw [if_neg (by omega)]
      norm_num
      omega

theorem early_two_width_bound_arith0143 {a b : ℕ} (ha : 4≤a)
    (h : earlyDelta0143 a b 2 * (a+b+(a+b-2+2)-2) ≤ a*2*(2*a-4+2)) :
    b ≤ if a%2=0 ∨ b%2=1 then (a-1)*(a-2)/2 else (a-1)*(a-1) := by
  rw [earlyDelta_two0143] at h
  have hmul : a*2*(2*a-4+2)=4*(a*(a-1)) := by
    rw [show 2*a-4+2=2*(a-1) by omega]
    ring
  have hgap₁ : a*(a-1)=(a-1)*(a-2)+2*(a-1) := by
    calc
      a*(a-1)=((a-2)+2)*(a-1) := by rw [show a-2+2=a by omega]
      _=(a-1)*(a-2)+2*(a-1) := by ring
  have hgap₂ : a*(a-1)=(a-1)*(a-1)+(a-1) := by
    calc
      a*(a-1)=((a-1)+1)*(a-1) := by rw [show a-1+1=a by omega]
      _=(a-1)*(a-1)+(a-1) := by ring
  rw [hmul] at h
  by_cases he : a%2=0 ∨ b%2=1
  · rw [if_pos he] at h ⊢
    omega
  · rw [if_neg he] at h ⊢
    omega

#print axioms earlyDelta_eq0143
#print axioms early_width_bound_arith0143
#print axioms earlyDelta_two0143
#print axioms early_two_width_bound_arith0143
end RectangularH3
