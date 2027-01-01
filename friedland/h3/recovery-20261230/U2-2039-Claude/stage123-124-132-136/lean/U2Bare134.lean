import U2Bare133
namespace RectangularH3.U2Jan.Num120
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
variable {a b c r m s n g i j p q d h e l x W:Nat}
variable {T J:Nat} {D B G lo hi:Nat→Nat}

def offer134 (a b r i:Nat):Nat:=count a r i*shared a b r i+r
def want134 (a b c r i:Nat):Nat:=K a b r i*ell a c r i+(count a r i+count a r (prev a i))
def dest134 (a i:Nat):Nat:=next a (next a i)
def bill134 (a b c r i:Nat):Nat:=want134 a b c r (dest134 a i)

theorem global134 (ha:0<a) (scale:r+e=a*b) (ll:l+2=a+b)
    (vol:c*e+a*J≤r*l)
    (lo:∀i,i<a→b≤count a r i+count a r (next a i))
    (hi:∀i,i<a→count a r i≤b)
    (up:∀i,i<a→count a r i+count a r (prev a i)≤c):
    sumV (bill134 a b c r) a+a*J≤sumV (offer134 a b r) a:=by
  let f:=count a r
  let H:=fun i=>f i*f (next a i)
  let base:=fun i=>K a b r i*ell a c r i
  let cash:=fun i=>f i*shared a b r i
  have before:sumV (fun i=>f (prev a i)) a=r:=(prev133 f ha).trans (total133 r ha)
  have cross:sumV (fun i=>H (prev a i)) a=sumV H a:=prev133 H ha
  have eq:sumV (fun i=>base i+c*f i+b*f (prev a i)+H i) a=
      sumV (fun i=>b*c+cash i+H (prev a i)) a:=by
    refine congr133 fun i lt=>?_
    have np:next a (prev a i)=i:=by
      unfold next prev
      split <;>split <;>omega
    unfold H
    rw [np]
    exact trade133 (lo i lt) (hi i lt) (up i lt)
  have full:sumV f a=r:=total133 r ha
  rw [split126,split126,split126,split126,split126,factorL133,factorL133,
    const126,before,full,cross] at eq
  have extras:sumV (bill134 a b c r) a=sumV base a+(r+r):=by
    unfold bill134 dest134
    rw [next133 (fun i=>want134 a b c r (next a i)) ha,next133 _ ha]
    change sumV (fun i=>base i+(f i+f (prev a i))) a=_
    rw [split126,split126,full,before]
  change _≤sumV (fun i=>cash i+r) a
  rw [extras,split126,const126]
  have ce:=congrArg (fun z=>z*c) scale
  have lr:=congrArg (fun z=>z*r) ll
  rw [Nat.add_mul,Nat.mul_comm e c,Nat.mul_comm r c,Nat.mul_assoc] at ce
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm l r] at lr
  omega
#print axioms global134
end RectangularH3.U2Jan.Num120
