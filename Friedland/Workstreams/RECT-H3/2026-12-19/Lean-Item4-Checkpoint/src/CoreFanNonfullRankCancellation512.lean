import Target

namespace RectangularH3.FortyEight.SmallWide

/-- Exact old-scale cancellation in the nonfull branch. -/
theorem nonfull_rank_cancellation512
    (a b c r E L p m d J ν σ : ℕ)
    (hL : L+2=a+b) (hE : E+r=a*b) (hCharge : σ+c*E=r*L)
    (hCorank : ν+J=a*b*c)
    (hOld : d+(c-p)*(E-p)+r*(a+b+c)=r*m+2*r+J) :
    d+ν+σ+(c-p)*(E-p)=r*m := by
  have hD : r*(a+b+c)=2*r+σ+a*b*c := by
    calc
      _ = r*(L+2+c) := by rw [hL]
      _ = r*L+2*r+c*r := by rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm r 2,Nat.mul_comm r c]
      _ = 2*r+σ+c*(E+r) := by rw [← hCharge,Nat.mul_add]; ac_rfl
      _ = _ := by rw [hE,Nat.mul_comm c (a*b)]
  rw [hD,← hCorank] at hOld
  omega

#print axioms nonfull_rank_cancellation512
end RectangularH3.FortyEight.SmallWide
