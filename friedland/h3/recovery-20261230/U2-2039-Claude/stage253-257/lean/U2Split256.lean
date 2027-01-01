import U2Split255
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
namespace Roomy
variable (u:Roomy a b c r m d H P Q V)
theorem cell (i:Fin a):
    u.plan.Cell b c r i (prev59 i) (A i) (K a b r (A i).val) (ell a c r (A i).val-2):=by
  let g:=A i
  have lo:=u.flex.start
  have hi:=u.flex.last
  have big:=u.big
  have small:=u.small
  have top:=u.top
  have gap:=u.gap
  have hh:H≤floor254 m:=by unfold floor254;omega
  have width:=u.flex.bands
  have h:=u.flex.height g.isLt
  have z:=u.flex.bounds g.val
  have w:=u.flex.widths g.isLt
  have rt:=u.flex.right
  have e:ell a c r g.val-2+2=ell a c r g.val:=by omega
  have one:send i 0=g:=rfl
  have two:send (prev59 i) 1=g:=by
    change next59 (next59 (next59 (prev59 i)))=A i
    rw [(cycle59 (by omega) i).2.1];rfl
  have diff:i≠prev59 i:=Ne.symm (cycle59 (by omega) i).2.2.1
  change u.plan.Cell b c r i (prev59 i) g _ _
  refine ⟨one,two,diff,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [u.countEq]
    change b=count a r g.val+(b-count a r g.val)
    omega
  · rw [u.countEq,u.countEq,e]
    change c=count a r g.val+count a r (prev a g.val)+
      (c-(count a r g.val+count a r (prev a g.val)))
    omega
  · have t:u.plan.h i≤d+1:=u.plan.last i
    change u.plan.h i+5≤ell a c r g.val-2+2
    omega
  · have t:u.plan.h (prev59 i)≤d+1:=u.plan.last _
    change u.plan.h (prev59 i)+5≤ell a c r g.val-2+2
    omega
  · have t:=u.plenty i 0 (by decide)
    rw [e]
    omega
  · have t:=u.plenty (prev59 i) 1 (by decide)
    rw [e]
    omega
  · change a+2*(d+1)≤K a b r g.val
    omega
  · rw [e];exact u.pay i
  intro k t ht
  rw [e]
  exact ample254 hi big small gap h.1 u.bound (u.plenty k t ht)

include u in
theorem grid:GridSpan a b c r:=by
  refine u.plan.grid u.size u.wide fun g=>?_
  have h:3≤a:=by have:=u.flex.start;omega
  have e:A (prev59 (prev59 g))=g:=by rw [A,(cycle59 h (prev59 g)).2.1,(cycle59 h g).2.1]
  have t:=u.cell (prev59 (prev59 g))
  rw [e] at t
  exact ⟨_,_,_,_,t⟩

#print axioms grid
end Roomy
end
end RectangularH3.U2Jan.Split
