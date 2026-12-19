import Target

namespace RectangularH3.FortyEight.SmallWide

/-- Cancel the exact old-scale, corank and critical-rank charges only
after the upper and lower estimates refer to one tensor rank. -/
theorem full_contact_charge_cancellation490
    (a b c r E L w g H t m mrank J ν σ : ℕ)
    (hL : L+2=a+b) (hE : E+r=a*b) (hCharge : σ+c*E=r*L)
    (hCorank : ν+J=a*b*c) (hw : w≤c)
    (hLower : g*H+g*t≤mrank)
    (hUpper : mrank+c*H+r*(a+b+c) ≤ r*m+2*r+J+(w+g)*H) :
    g*t+ν+σ+(c-w)*H≤r*m := by
  have hD : r*(a+b+c)=2*r+σ+a*b*c := by
    calc
      _ = r*(L+2+c) := by rw [hL]
      _ = r*L+2*r+c*r := by rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm r 2,Nat.mul_comm r c]
      _ = 2*r+σ+c*(E+r) := by rw [← hCharge,Nat.mul_add]; ac_rfl
      _ = _ := by rw [hE,Nat.mul_comm c (a*b)]
  have hH : (c-w)*H+w*H=c*H := by rw [← Nat.add_mul,Nat.sub_add_cancel hw]
  rw [hD,← hCorank,Nat.add_mul] at hUpper
  rw [←hH] at hUpper
  omega

#print axioms full_contact_charge_cancellation490
end RectangularH3.FortyEight.SmallWide
