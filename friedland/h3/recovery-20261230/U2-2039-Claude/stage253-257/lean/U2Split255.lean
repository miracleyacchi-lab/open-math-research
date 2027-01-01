import U2Split237
import U2Split254
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
variable {a b c r m:ℕ}
open Num120
variable {d H:ℕ} {P Q V:ℕ→ℕ}

structure Roomy (a b c r m d H:ℕ) (P Q V:ℕ→ℕ):Prop where
  flex:Flex a b c r m d H
  big:216≤d
  small:7*(d+1)≤m
  gap:d+7≤H
  top:3*H≤m
  money:Parts254 a b c r m P Q V

namespace Roomy
variable (u:Roomy a b c r m d H P Q V)
def plan:Plan a where
  lo:=u.flex.start
  hi:=u.flex.last
  D:=d+1
  n:=fun i t=>if t=0 then P i.val else if t=1 then Q i.val else 1
  h:=shared59 b r
  v:=fun i=>V i.val
  one:=fun _=>rfl
  plenty:=by
    intro i t ht
    have z:=u.money.bounds i.val i.isLt
    have x:=u.small
    have q:=u.big
    have z':3*(d+1)≤floor254 m:=by unfold floor254;omega
    split_ifs <;>omega
  first:=fun i=>(u.money.bounds i.val i.isLt).2.2.2
  last:=fun i=>(u.flex.share i.isLt).2

theorem countEq (i:Fin a):u.plan.M i=count59 r i:=(u.money.bounds _ i.isLt).2.2.1
theorem size:Fintype.card u.plan.Point=r:=by
  rw [u.plan.total]
  exact (Finset.sum_congr rfl (fun i _=>u.countEq i)).trans (counts59 (by have:=u.flex.start;omega) _)

theorem wide (i:Fin a):b+u.plan.h i=u.plan.M i+u.plan.M (next59 i):=by
  rw [u.countEq,u.countEq]
  change b+shared59 b r i=_
  have t:=u.flex.rates
  exact Nat.add_sub_of_le (pair59 t.1 t.2.2.1 t.2.2.2.1 i).1

theorem plenty (i:Fin a) (t:Fin 3) (h:t≠2):floor254 m≤u.plan.n i t:=by
  have z:=u.money.bounds i.val i.isLt
  change floor254 m≤(if t=0 then P i.val else if t=1 then Q i.val else 1)
  split_ifs <;>omega

include u in
theorem bound:r≤8*(m+1):=by
  have p:=u.flex.start
  have x:=Nat.mul_le_mul_left (m+1) u.flex.last
  have y:r<(m+1)*a:=by
    rw [u.flex.cut]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0<a)).mp (Nat.lt_succ_self _)
  rw [Nat.mul_comm _ 8] at x
  omega

theorem pay (i:Fin a):
    K a b r (A i).val*ell a c r (A i).val+
      (u.plan.M (A i)+u.plan.M (prev59 (A i)))+u.plan.v i≤
    r+u.plan.n i 0*u.plan.h i+u.plan.h i+
      u.plan.n (prev59 i) 1*u.plan.h (prev59 i)+u.plan.v (prev59 i):=by
  rw [u.countEq,u.countEq]
  exact u.money.price _ i.isLt
#print axioms pay
end Roomy
end
end RectangularH3.U2Jan.Split
