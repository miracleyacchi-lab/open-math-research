import Mathlib.Tactic.Linarith
namespace RectangularH3.Backwards107.YearEnd
/-- No small-gap or perfect-rank hypothesis. Both losses consume one budget. -/
theorem u2_the_two_genuine_period_budgets_pay_all_shared_and_per_owner_losses_even_without_small_volume_slack_dec27
 {k h r c t d E u S g:ℕ}(kp:0<k)(kh:k≤h)(kt:k≤t)(paid:k*r≤t*h)
 (density:t*d+(t-k)*u+S≤k*E)(balance:h*E=r*d+g)(total:h+c=r):
 k*(c*u)+h*S≤k*g ∧ c*u+S≤g:=by
 have add:=congrArg (fun x:ℕ=>x*u) (Nat.sub_add_cancel kt)
 change (t-k+k)*u=t*u at add
 have lifted:t*(d+u)+S≤k*(E+u):=by nlinarith only [density,add]
 have upper:=Nat.mul_le_mul_left h lifted
 have lower:=Nat.mul_le_mul_right (d+u) paid
 have mass:=congrArg (fun x:ℕ=>k*x) balance
 have split:=congrArg (fun x:ℕ=>k*u*x) total
 change k*(h*E)=k*(r*d+g) at mass
 change k*u*(h+c)=k*u*r at split
 have all:k*(c*u)+h*S≤k*g:=by nlinarith only [upper,lower,mass,split]
 have separate:=Nat.mul_le_mul_right S kh
 exact ⟨all,Nat.le_of_mul_le_mul_left (show k*(c*u+S)≤k*g by nlinarith only [all,separate]) kp⟩
end RectangularH3.Backwards107.YearEnd
