import U2Split249
import U2Split248
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
variable {a b c r m d H:ℕ}
open Num120

theorem special250 (ha:b+d=2*r/5) (hb:2*r≤5*(b+d)+1)
    (eq:c=b+d+(d+3)) (i:Fin 5):
    shared59 b r i+2≤ell 5 c r (Split.A i).val ∧
    shared59 b r (prev59 i)+2≤ell 5 c r (Split.A i).val:=by
  have ff (p:ℕ):p*r/5=p*(r/5)+p*(r%5)/5:=by
    have e:p*r=p*(r%5)+(p*(r/5))*5:=by
      rw [Nat.mul_assoc p (r/5),←Nat.mul_add,show r%5+r/5*5=r by rw [Nat.mul_comm (r/5),Nat.mod_add_div]]
    conv => lhs;rw [e,Nat.add_mul_div_right _ _ (by decide : 0<5)]
    exact Nat.add_comm _ _
  rw [ff 2] at ha
  have er:r=r%5+r/5*5:=(show r%5+r/5*5=r by rw [Nat.mul_comm (r/5),Nat.mod_add_div]).symm
  have t:r%5=0 ∨ r%5=3:=by
    have k:r%5=0 ∨ r%5=1 ∨ r%5=2 ∨ r%5=3 ∨ r%5=4:=by omega
    rcases k with u|u|u|u|u <;> norm_num [u] at ha er ⊢ <;> omega
  fin_cases i <;> norm_num [Split.A,shared59,count59,next59,prev59,ell,prev,count,dist59] <;>
    (try simp only [ff 2,ff 3,ff 4]) <;> rcases t with u|u <;> norm_num [u] at ha er ⊢ <;> omega

theorem slack250 (u:Shift a b c (expected a b c) m d H) (hd:38≤d) (i:Fin a):
    shared59 b (expected a b c) i+2≤ell a c (expected a b c) (Split.A i).val ∧
    shared59 b (expected a b c) (prev59 i)+2≤ell a c (expected a b c) (Split.A i).val:=by
  have gap:=u.gap
  have t:=u.up.left
  have z:=u.right
  by_cases h:H=d+3
  · obtain ⟨a5,vol⟩:=(gap249 u.up.start u.up.last hd t z).2 h
    subst a
    exact special250 t vol (by omega) i
  have c1:shared59 b (expected a b c) i≤d+1:=(u.up.share i.isLt).2
  have c2:shared59 b (expected a b c) (prev59 i)≤d+1:=(u.up.share (prev59 i).isLt).2
  have hq:=(u.height (Split.A i).isLt).1
  omega

#print axioms special250
#print axioms slack250
end
end RectangularH3.U2Jan
