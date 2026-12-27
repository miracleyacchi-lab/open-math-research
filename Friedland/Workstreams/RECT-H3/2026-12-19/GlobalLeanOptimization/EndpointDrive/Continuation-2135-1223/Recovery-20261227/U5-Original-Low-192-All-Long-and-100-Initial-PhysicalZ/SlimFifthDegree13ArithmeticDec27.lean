import UpperCanonical193
open RectangularH3 RectangularH3.Backwards107 RectangularH3.PaperPencil
namespace RectangularH3.V24Central
set_option maxHeartbeats 2000000
theorem degree13 {a b t c r m : ℕ} (ha : 13≤a) (hb : 0<b) (hc : a+b-2+t=c)
    (hr : expected a b c=r) (hm : r/a=m) :
    b*t+ b*(a+b-2+c) < (2*m+2)*(a+b-2+c) ∧
    2*m*(a+b-2+c) < b*t + (b+1)*(a+b-2+c) := by
  obtain ⟨le,lt⟩ := native_rank_slack_738 a b c (by omega) hb
  rw [hr] at le lt
  have pos : 0<a := by omega
  have ml : m*a ≤ r := (Nat.le_div_iff_mul_le pos).mp hm.ge
  have mh : r < (m+1)*a := (Nat.div_lt_iff_lt_mul pos).mp (by omega)
  have lp : 0<a+b-2+c := by omega
  have eq : t+(a+b-2+c)=2*c := by omega
  have et := congrArg (fun x:ℕ => a*b*x) eq
  constructor
  · have h := le.trans_lt (Nat.mul_lt_mul_of_pos_right mh lp)
    apply Nat.lt_of_mul_lt_mul_left (a:=a)
    nlinarith only [et,h]
  · have h := lt_of_le_of_lt (Nat.mul_le_mul_right _ ml) lt
    apply Nat.lt_of_mul_lt_mul_left (a:=a)
    nlinarith only [et,h,Nat.mul_le_mul_right (a+b-2+c) (show 2≤a by omega)]
#print axioms degree13
end RectangularH3.V24Central
