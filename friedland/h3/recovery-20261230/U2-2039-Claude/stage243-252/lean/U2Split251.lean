import U2Split249
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
variable {a b c r m d H:ℕ}
open Num120

theorem high251 (lo:5≤a) (hi:a≤8) (hd:38≤d) (small:24*(d+1)≤m)
    (lt:b+d=2*r/a) (ct:m=r/a)
    {E:ℕ} (total:r+E=a*b) (vol:c*E≤r*L a b):c≤b+d+2*(d+1):=by
  have ha:0<a:=by omega
  have upper:2*r<(b+d+1)*a:=(Nat.div_lt_iff_lt_mul ha).mp (by omega)
  have lower:2*m≤b+d:=by
    rw [lt,ct]
    apply (Nat.le_div_iff_mul_le ha).mpr
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  let l:=L a b
  have ll:l≤b+6:=by unfold l L;omega
  have h:a*b*c≤r*(l+c):=by
    rw [←total,Nat.add_mul,Nat.mul_add,Nat.add_comm (r*c),Nat.mul_comm E c]
    exact Nat.add_le_add_right vol _
  have h2:=Nat.mul_le_mul_right (l+c) upper.le
  have v:2*b*c≤(b+d+1)*(l+c):=by
    apply Nat.le_of_mul_le_mul_left _ ha
    nlinarith only [h,h2]
  by_contra! step
  have gt:b≥47*d+48:=by omega
  have t:=Nat.mul_le_mul_left (b-(d+1)) step.le
  have z:2*b*c=(b+d+1)*c+(b-(d+1))*c:=by
    rw [←Nat.add_mul,show b+d+1+(b-(d+1))=2*b by omega]
  have y:=Nat.mul_le_mul_left (b+d+1) ll
  have edge:b-(d+1)+(d+1)=b:=by omega
  have price:(b+d+1)*(b+6)<(b-(d+1))*(b+d+2*(d+1)):=by
    have o:=Nat.mul_le_mul_right d gt
    have p:=Nat.mul_le_mul_left b hd
    have t:=congrArg (fun k=>k*(b+d+2*(d+1))) edge
    nlinarith only [o,p,t,gt,hd]
  rw [z,Nat.mul_add] at v
  omega

theorem base251 (ha:5≤a) (edge:L a b+5≤c) (lt:b+d=2*expected a b c/a):b+d≤c:=by
  have vol:=ceil249 (b:=b) (c:=c) ha
  by_contra! step
  have h:a*(b+d)≤2*expected a b c:=by rw [lt,Nat.mul_comm];exact Nat.div_mul_le_self _ _
  have v:a*(c+1)≤2*expected a b c:=le_trans (Nat.mul_le_mul_left _ step) h
  have z:2*b≤L a b+c:=by unfold L at edge ⊢;omega
  have p:=Nat.mul_le_mul_right (L a b+c) v
  have q:=Nat.mul_le_mul_left (a*c) z
  have s:=Nat.mul_le_mul_right (L a b+c) ha
  nlinarith only [p,q,s,vol]

#print axioms high251
#print axioms base251
end
end RectangularH3.U2Jan
