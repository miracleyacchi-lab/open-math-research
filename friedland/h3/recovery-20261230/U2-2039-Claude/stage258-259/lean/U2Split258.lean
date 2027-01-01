import U2Stage257
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
variable {a b c r m d H:ℕ}
open Num120

theorem short258 (lo:5≤a) (hi:a≤8) (hb:19226≤b) (cap:deficit a b c≤3*b)
    (sm:2*expected a b c/a-b<38)
    (total:expected a b c+deficit a b c=a*b)
    (vol:c*deficit a b c≤expected a b c*L a b):near131 a b c:=by
  let r:=expected a b c
  let E:=deficit a b c
  let l:=L a b
  have ll:l+2=a+b:=by unfold l L;omega
  change 2*r/a-b<38 at sm
  have v:2*r<(b+38)*a:=(Nat.div_lt_iff_lt_mul (by omega : 0<a)).mp (by omega)
  rw [Nat.mul_comm (b+38) a] at v
  have w:a*(b-38)≤2*E:=by rw [Nat.mul_sub];rw [Nat.mul_add] at v;unfold r E at *;omega
  have side:a=5 ∨ a=6:=by
    by_contra! h
    have x:=Nat.mul_le_mul_right (b-38) (show 7≤a by omega)
    unfold E at w
    omega
  have e:(b-38)*c≤(b+38)*l:=by
    apply Nat.le_of_mul_le_mul_left _ (show 0<a by omega)
    have x:=Nat.mul_le_mul_right c w
    have y:=Nat.mul_le_mul_right l v.le
    have z:c*E≤r*l:=vol
    nlinarith only [x,y,z]
  have u:c-l≤76:=by
    by_contra! h
    have z:=Nat.mul_le_mul_left (b-38) (show l+77≤c by omega)
    have k:=(Nat.sub_add_cancel (by omega : 38≤b))
    have f:=congrArg (fun t=>t*l) k
    nlinarith only [e,z,k,f,hb,ll,side.elim (fun z=>show a≤6 by omega) (fun z=>by omega)]
  have small:=(Nat.mul_le_mul u (show 3*(c-l)+25≤3*76+25 by omega))
  exact ⟨side,show (c-l)*(3*(c-l)+25)<l by omega⟩

theorem wide258 (lo:5≤a) (lt:b+d=2*r/a) (ct:m=r/a) (w:13*d+15≤b):7*(d+1)≤m:=by
  have s:r<(r/a+1)*a:=(Nat.div_lt_iff_lt_mul (by omega : 0<a)).mp (Nat.lt_succ_self _)
  have z:b+d<2*(m+1):=by
    rw [lt,ct]
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<a)).mpr
    rw [Nat.mul_assoc];omega
  omega

theorem sixth258 (lo:5≤a) (lt:b+d=2*expected a b c/a) (edge:L a b+5≤c)
    (short:6*(c-L a b)+33≤b):13*d+15≤b:=by
  let r:=expected a b c
  let l:=L a b
  let t:=c-l
  have vl:r*(l+c)<a*b*c+(l+c):=ceil249 lo
  have hr:a*(b+d)≤2*r:=by rw [lt,Nat.mul_comm];exact Nat.div_mul_le_self _ _
  have ht:c=l+t:=by unfold t l;omega
  have ll:b≤l:=by unfold l L;omega
  have s:d*(2*l+t)<b*t+(2*l+t):=by
    apply Nat.lt_of_mul_lt_mul_left (a:=a)
    have m:=Nat.mul_le_mul_right (l+c) hr
    have n:=Nat.mul_le_mul_right (l+c) (show 2≤a by omega)
    rw [ht] at vl m n
    nlinarith only [vl,m,n]
  have cut:6*t+33≤b:=short
  have price:13*(b*t)+(30*(2*l+t))≤b*(2*l+t):=by
    have e:=Nat.mul_le_mul_left (b-30) ll
    have f:=Nat.mul_le_mul_left b cut
    have y:=Nat.sub_add_cancel (show 30≤b by omega)
    have k:=congrArg (fun n=>n*l) y
    have z:=congrArg (fun n=>n*b) y
    nlinarith only [e,f,k,z,cut]
  have p:0<2*l+t:=by omega
  apply Nat.le_of_mul_le_mul_right _ p
  nlinarith only [s,price]

#print axioms short258
#print axioms sixth258
end
end RectangularH3.U2Jan
