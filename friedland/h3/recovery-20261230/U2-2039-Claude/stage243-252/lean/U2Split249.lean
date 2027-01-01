import U2Stage242
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
variable {a b c r m d H:ℕ}
open Num120

theorem ceil249 (ha:5≤a):
    expected a b c*(L a b+c)<a*b*c+(L a b+c):=by
  have h:0<L a b+c:=by unfold L;omega
  have v:a+b+c-2=L a b+c:=by unfold L;omega
  unfold expected
  rw [Nat.ceilDiv_eq_add_pred_div,v]
  have z:=Nat.div_mul_le_self (a*b*c+(L a b+c)-1) (L a b+c)
  omega

theorem gap249 (lo:5≤a) (hi:a≤8) (hd:38≤d) (lt:b+d=2*expected a b c/a)
    (rt:c=b+d+H):d+(a-2)≤H ∧
      (H=d+3→a=5 ∧ 2*expected a b c≤a*(b+d)+1):=by
  let l:=L a b
  let r:=expected a b c
  have vol:r*(l+c)<a*b*c+(l+c):=ceil249 lo
  have p:a*(b+d)≤2*r:=by rw [lt,Nat.mul_comm];exact Nat.div_mul_le_self _ _
  have ll:l+2=a+b:=by unfold l L;omega
  have z:l=b+(a-2):=by omega
  have gap:d+(a-2)≤H:=by
    by_contra! h
    have w:b*(H+1)≤b*(d+(a-2)):=Nat.mul_le_mul_left _ h
    have q:2*b*c+(b+d*d)≤(b+d)*(l+c):=by
      rw [z,rt]
      nlinarith only [w,Nat.zero_le (d*H),Nat.zero_le (d*(a-2))]
    have q':=Nat.mul_le_mul_left a q
    have s:=Nat.mul_le_mul_right (l+c) p
    have f:=Nat.mul_le_mul_right (b+d*d) lo
    have dd:=Nat.mul_le_mul_left d hd
    have bound:2*(l+c)≤5*(b+d*d):=by omega
    nlinarith only [vol,q',s,f,bound]
  refine ⟨gap,fun eq=>⟨by omega,?_⟩⟩
  by_contra! h
  have w:a*(b+d)+2≤2*r:=by omega
  have q:2*b*c≤(b+d)*(l+c):=by
    rw [rt,eq,show l=b+3 by omega]
    nlinarith
  have q':=Nat.mul_le_mul_left a q
  have s:=Nat.mul_le_mul_right (l+c) w
  nlinarith only [q',s,vol]

#print axioms gap249
end
end RectangularH3.U2Jan
