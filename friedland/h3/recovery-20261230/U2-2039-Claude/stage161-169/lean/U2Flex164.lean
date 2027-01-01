import U2Flex163
namespace RectangularH3.U2Jan.Num120
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
variable {a b c r m s n g i j p q d h e l x W:Nat}
variable {T J X H U:Nat} {D B G lo hi:Nat→Nat}

theorem inside164 (hi:i<a):prev a i<a:=by unfold prev;split <;>omega
theorem dest164 (hi:i<a):dest134 a i<a:=by unfold dest134 next;repeat' first|omega|split

namespace Flex
variable (u:Flex a b c r m d H)
include u

theorem widths (hi:i<a):
    b+d≤count a r i+count a r (prev a i) ∧
    count a r i+count a r (prev a i)≤b+d+1:=by
  have v:=two163 (r:=r) (a:=a) (i:=prev a i) (by omega) (inside164 hi)
  rw [show next a (prev a i)=i by unfold next prev;repeat' first|omega|split] at v
  rw [u.left,Nat.add_comm (count a r i)]
  exact v

theorem ask (hi:i<a) (hj:j<a):want134 a b c r i≤want134 a b c r j+(m+H+1):=by
  have w:=u.bands
  have p:=u.pos
  have l:=u.room
  have h:=u.gap
  have x:=u.widths hi
  have y:=u.widths hj
  obtain ⟨_,li,_,ki⟩:=u.height hi
  obtain ⟨lj,_,kj,_⟩:=u.height hj
  have upper:=Nat.mul_le_mul ki li
  have lower:=Nat.mul_le_mul kj lj
  have e:(b-m)*H=(b-(m+1))*(H-1)+(b-(m+1))+H:=by
    rw [show b-m=(b-(m+1))+1 by omega,Nat.succ_mul]
    have t:=Nat.mul_add (b-(m+1)) (H-1) 1
    rw [Nat.sub_add_cancel (by omega),Nat.mul_one] at t
    omega
  unfold want134
  omega

theorem give (hi:i<a) (hj:j<a):offer134 a b r i≤offer134 a b r j+(m+d+1):=by
  have x:=Nat.mul_le_mul (u.bounds i).2 (u.share hi).2
  have y:=Nat.mul_le_mul (u.bounds j).1 (u.share hj).1
  rw [Nat.succ_mul,Nat.mul_add,Nat.mul_one] at x
  unfold offer134
  omega

theorem choose (vol:c*e+a*d≤r*l) (sum:r+e=a*b) (ll:l+2=a+b):
    ∃q:Nat→Nat,(∀i,i<a→H≤q i ∧ q i≤m-H) ∧
      ∀i,i<a→bill134 a b c r i+q i*shared a b r i≤
        offer134 a b r i+q (prev a i)*shared a b r (prev a i):=by
  have p:=u.start
  have w:=u.bands
  have e2:=u.right
  have z:=u.room
  have h:=u.gap
  refine flex162 (by omega) u.last u.pos (fun i hi=>u.share hi) ?_ u.margin ?_
  · intro i hi j hj
    have v:=u.give hi hj
    have t:=u.ask (dest164 hj) (dest164 hi)
    unfold bill134
    omega
  refine global134 (by omega) sum ll vol ?_ ?_ ?_
  · intro i _
    have x:=u.bounds i
    have y:=u.bounds (next a i)
    have t:=u.pos
    omega
  · intro i _
    have x:=u.bounds i
    omega
  intro i hi
  have x:=u.widths hi
  omega

#print axioms choose
end Flex
end RectangularH3.U2Jan.Num120
