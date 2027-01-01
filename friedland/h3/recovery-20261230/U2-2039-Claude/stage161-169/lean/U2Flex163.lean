import U2Flex162
namespace RectangularH3.U2Jan.Num120
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
variable {a b c r m s n g i j p q d h e l x W:Nat}
variable {T J X H U:Nat} {D B G lo hi:Nat→Nat}

theorem floor163 (ha:0<a) (i w r:Nat):
    w*r/a≤(i+w)*r/a-i*r/a ∧ (i+w)*r/a-i*r/a≤w*r/a+1:=by
  have up (j:Nat):j*r<(j*r/a+1)*a:=
    (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self _)
  have down (j:Nat):j*r/a*a≤j*r:=Nat.div_mul_le_self _ _
  have high:(i+w)*r/a<i*r/a+w*r/a+2:=by
    apply (Nat.div_lt_iff_lt_mul ha).mpr
    have hi:=up i
    have hw:=up w
    rw [Nat.succ_mul] at hi hw
    rw [Nat.add_mul,Nat.add_mul _ 2,Nat.add_mul,Nat.two_mul]
    omega
  have low:i*r/a+w*r/a≤(i+w)*r/a:=by
    apply (Nat.le_div_iff_mul_le ha).mpr
    rw [Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (down i) (down w)
  have non:=Nat.zero_le (w*r/a)
  omega

theorem two163 (ha:0<a) (hi:i<a):
    2*r/a≤count a r i+count a r (next a i) ∧
    count a r i+count a r (next a i)≤2*r/a+1:=by
  have sq:count a r (next a i)=count a r (i+1):=by
    unfold next
    split
    · rfl
    rw [show i+1=a by omega]
    unfold count
    rw [Nat.add_mul a 1 r,Nat.one_mul,Nat.add_comm (a*r),Nat.add_mul_div_left _ _ ha,
      Nat.mul_div_cancel_left _ ha]
    simp
  have s:=floor163 ha i 2 r
  have z (t:Nat):t*r/a≤(t+1)*r/a:=Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have z1:=z i
  have z2:=z (i+1)
  rw [sq]
  unfold count
  rw [show i+2=i+1+1 by omega] at s
  omega

structure Flex (a b c r m d H:Nat):Prop where
  start:5≤a
  last:a≤8
  pos:0<d
  room:2*H≤m
  gap:d+6≤H
  left:b+d=2*r/a
  right:c=b+d+H
  cut:m=r/a
  margin:H*(d+1)+4*(3*m)+8<(m-H+1)*d

namespace Flex
variable (u:Flex a b c r m d H)
include u

theorem bands:2*m≤b+d ∧ b+d≤2*m+1:=by
  have p:=u.start
  have ha:0<a:=by omega
  rw [u.left,u.cut]
  have l:=Nat.div_mul_le_self r a
  have l':r<(r/a+1)*a:=(Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self _)
  constructor
  · apply (Nat.le_div_iff_mul_le ha).mpr
    rw [Nat.mul_assoc]
    omega
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul ha).mpr
  rw [Nat.succ_mul] at l'
  rw [Nat.succ_mul (2*(r/a)+1),Nat.succ_mul (2*(r/a)),Nat.mul_assoc 2]
  omega

theorem bounds (i:Nat):m≤count a r i ∧ count a r i≤m+1:=by
  have p:=u.start
  simpa only [Nat.one_mul,count,u.cut] using floor163 (a:=a) (by omega) i 1 r

theorem share (hi:i<a):d≤shared a b r i ∧ shared a b r i≤d+1:=by
  have p:=u.start
  have v:=two163 (r:=r) (by omega) hi
  have l:=u.left
  unfold shared
  omega

theorem height (hg:g<a):H-1≤ell a c r g ∧ ell a c r g≤H ∧
    b-(m+1)≤K a b r g ∧ K a b r g≤b-m:=by
  have w:=u.bounds g
  have v:=two163 (r:=r) (a:=a) (i:=prev a g) (by omega) (by unfold prev;split <;>omega)
  rw [show next a (prev a g)=g by unfold next prev;repeat' first|omega|split] at v
  have y:=u.right
  have z:=u.left
  unfold ell K
  omega

#print axioms height
end Flex
end RectangularH3.U2Jan.Num120
