import Lean.Elab.Tactic.Omega

/-! Budget for old ranks plus additional fixed radial labels, after
protecting s owner marks and m exceptional marks. Here F is the number
of fixed labels in the cluster; N is exterior and is not interpolated. -/
namespace RectangularH3.FortyEight.Wide67

theorem fixed_capacity87 {a b L s m Y W F N R E P n q d : Nat}
    (hs : 1 ≤ s) (hL : L+2 = a+b) (hW : W = s*(s-1))
    (hE : E = s*L+Y) (hR : R+E = a*b) (hF : F+N = R)
    (hP : P ≤ Y+W) (hN : m*L ≤ N)
    (hcount : n+q+(s+m) ≤ F+P)
    (hspan : d+(s+m)*(s+m) ≤ (s+m)*(a+b)+q) :
    d+n ≤ a*b := by
  have hW' : W+s = s*s := by
    calc
      W+s = s*(s-1)+s := by rw [hW]
      _ = s*(s-1+1) := (Nat.mul_succ s (s-1)).symm
      _ = s*s := by rw [Nat.sub_add_cancel hs]
  have hm : s*s+s*m = s*(s+m) := (Nat.mul_add s s m).symm
  have hk : s*(s+m)+m*(s+m) = (s+m)*(s+m) := (Nat.add_mul s m (s+m)).symm
  have hm' : m ≤ m*(s+m) := by
    simpa only [Nat.mul_one] using
      (Nat.mul_le_mul_left m (show 1 ≤ s+m by omega))
  have hmono : W+(s+m) ≤ (s+m)*(s+m) := by omega
  have hlin : (s+m)*(a+b) = s*L+m*L+(s+m)+(s+m) := by
    rw [← hL,Nat.mul_add,Nat.add_mul s m L,Nat.mul_two]
    omega
  omega

#print axioms fixed_capacity87
end RectangularH3.FortyEight.Wide67
