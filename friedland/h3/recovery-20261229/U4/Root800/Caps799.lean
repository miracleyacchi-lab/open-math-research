import Shape798
namespace RectangularH3.Upper.Ridge
open Move Link CrossRange Backwards107 Backwards107.YearEnd Fine
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 150000
variable {a b c s l r e:ℕ}

theorem dimensions799 (ha:48≤a) (ab:a≤b) (ll:l+2=a+b)
    (hs:8≤s) (top:s≤18) (miss:s*s≤l+3*s+12)
    (ok:l<216 ∨ keep793 s a b) :
    s≤17 ∧ a≤141 ∧ b≤316 ∧ l≤363 ∧ (256<l → 14≤s) ∧ (327<l → 15≤s ∧ a≤135) := by
  rcases ok with short|ok
  · have v:=Nat.mul_le_mul_left s hs
    by_cases u:18≤s
    · have z:=Nat.mul_le_mul_left s u;omega
    omega
  interval_cases s <;> norm_num [keep793,ceilings] at ok <;> omega

theorem span799 (ha:48≤a) (ab:a≤b) (ll:l+2=a+b)
    (sz:l≤363) (big:8*l<e) (lo:s*l≤e+72) (eq:r+e=a*b) (price:c*e≤r*l)
    (cut:256<l → 14≤s) (cut':327<l → 15≤s ∧ a≤135) :
    c≤1824 := by
  have lp:0<l:=by omega
  have u:(c+l)*e≤a*b*l:=by nlinarith only [price,congrArg (fun t=>t*l) eq]
  have area:4*(a*b)≤(l+2)^2:=by
    rw [ll];zify;nlinarith only [sq_nonneg ((b:ℤ)-a)]
  by_contra! hc
  rcases le_or_gt l 256 with small|x
  · have rate:8*(c+l)≤a*b:=by
      apply Nat.le_of_mul_le_mul_right _ lp
      nlinarith only [u,Nat.mul_le_mul_left (c+l) big.le]
    nlinarith only [rate,area,Nat.mul_le_mul_left l small,hc,small]
  rcases le_or_gt l 327 with mid|y
  · have low:13*l≤e:=by have z:=Nat.mul_le_mul_right l (cut x);omega
    have rate:13*(c+l)≤a*b:=by
      apply Nat.le_of_mul_le_mul_right _ lp
      nlinarith only [u,Nat.mul_le_mul_left (c+l) low]
    nlinarith only [rate,area,Nat.mul_le_mul_left l mid,hc,mid]
  obtain ⟨high,small⟩:=cut' y
  have low:44*l≤3*e:=by have z:=Nat.mul_le_mul_right l high;omega
  have rate:44*(c+l)≤3*(a*b):=by
    apply Nat.le_of_mul_le_mul_right _ lp
    nlinarith only [u,Nat.mul_le_mul_left (c+l) low]
  have w:=Nat.mul_le_mul_right (b-135) small
  have hb:135≤b:=by omega
  rw [Nat.mul_sub,Nat.mul_sub] at w
  have k:=Nat.mul_le_mul_left a hb
  have m:=Nat.mul_le_mul_left 135 hb
  nlinarith only [rate,show a*b+135*135≤135*b+a*135 by omega,sz,ll,hc]
#print axioms dimensions799
#print axioms span799
end RectangularH3.Upper.Ridge
