import Pay860
namespace RectangularH3.Upper.Ridge.Fine
open Move Link Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 14500000
set_option maxRecDepth 126000
variable {a b r e l c s : ℕ}
theorem cap864 (ha:48≤a) (ab:a≤b) (ll:l+2=a+b) (eq:r+e=a*b) (price:c*e≤r*l)
    (big:8*l<e) (hi:e+72<12*l) (short:l<Mini.Flight.first ((e+72)/l)) :
    l≤136 ∧ a≤69 ∧ b≤90 ∧ c≤318 := by
  let s:=(e+72)/l
  have lp:94≤l:=by omega
  have hs:8≤s:=(Nat.le_div_iff_mul_le (by omega:0<l)).mpr (by omega)
  have ht:s<12:=(Nat.div_lt_iff_lt_mul (by omega:0<l)).mpr hi
  have low:s*l≤e+72:=Nat.div_mul_le_self _ _
  change l<Mini.Flight.first s at short
  unfold Mini.Flight.first at short
  have lt:l≤136:=by split_ifs at short <;> omega
  refine ⟨lt,by omega,by omega,?_⟩
  by_contra! far
  have v:4*(a*b)≤(l+2)*(l+2):=by rw [ll];nlinarith only [sq_nonneg ((a:ℤ)-b)]
  have cost:4*(319+l)*e≤l*(l+2)*(l+2):=by
    have t:=Nat.mul_le_mul_right e far
    nlinarith only [t,price,Nat.mul_le_mul_right l v,congrArg (fun t=>t*l) eq]
  have cut (q u:ℕ) (sl:q*l≤e+72) (ul:l≤u) :
      4*(319+l)*(q*l)+0≤l*(l+2)*(u+2)+4*(319+l)*72:=by
    nlinarith only [cost,Nat.mul_le_mul_left (4*(319+l)) sl,
      Nat.mul_le_mul_left (l*(l+2)) (show l+2≤u+2 by omega)]
  have z:s=8 ∨ s=9 ∨ s=10 ∨ s=11:=by omega
  rcases z with e8|e9|e10|e11
  · have h:l≤106:=by rw [if_pos e8] at short;omega
    have w:=cut 8 106 (by omega) h
    nlinarith only [w,lp,h,mul_nonneg (show (0:ℤ)≤(l:ℤ)-94 by omega) (show (0:ℤ)≤106-l by omega)]
  · have h:l≤116:=by split_ifs at short <;> omega
    rw [e9] at low
    have w:=cut 9 116 low h
    nlinarith only [w,lp,h,mul_nonneg (show (0:ℤ)≤(l:ℤ)-94 by omega) (show (0:ℤ)≤116-l by omega)]
  · have h:l≤124:=by split_ifs at short <;> omega
    rw [e10] at low
    have w:=cut 10 124 low h
    nlinarith only [w,lp,h,mul_nonneg (show (0:ℤ)≤(l:ℤ)-94 by omega) (show (0:ℤ)≤124-l by omega)]
  rw [e11] at low
  have w:=cut 11 136 low lt
  nlinarith only [w,lp,lt,mul_nonneg (show (0:ℤ)≤(l:ℤ)-94 by omega) (show (0:ℤ)≤136-l by omega)]
#print axioms cap864
end RectangularH3.Upper.Ridge.Fine
