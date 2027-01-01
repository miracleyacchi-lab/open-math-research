import U2Bare129
namespace RectangularH3.U2Jan.Num120
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
variable {a b c r m s n g i j p q d h e l x W:Nat}
variable {t:Nat}

theorem trunc130 (ha:a=5 ∨ a=6) (length:l+2=a+b)
    (scale:r+e=a*b) (le:e≤r) (up:(l+t)*e≤r*l)
    (low:r*l<(l+t)*e+2*l+t) (small:t*(3*t+25)<l):
    a*t≤2*(r-e) ∧ 2*(r-e)<a*t+4:=by
  let z:=r-e
  have ze:r=z+e:=by unfold z;omega
  rw [ze,Nat.add_mul z e l,Nat.add_mul l t e,Nat.mul_comm l e] at up low
  have ur:t*e≤z*l:=by omega
  have lr:z*l<t*e+2*l+t:=by omega
  have eq:a*l=2*e+z+a*(a-2):=by
    rcases ha with rfl|rfl <;>omega
  have te:2*e+2≤a*l:=by rcases ha with rfl|rfl <;>omega
  have small1:=Nat.mul_le_mul_left t te
  have swap:t*(a*l)=a*t*l:=by rw [←Nat.mul_assoc,Nat.mul_comm t a]
  rw [Nat.mul_add,Nat.mul_left_comm t 2 e,swap,Nat.mul_comm t 2] at small1
  have htop:2*z<a*t+4:=by
    apply Nat.lt_of_mul_lt_mul_right (a:=l)
    rw [Nat.add_mul,Nat.mul_assoc 2 z l]
    omega
  have bound:z+a*(a-2)≤3*t+25:=by rcases ha with rfl|rfl <;>omega
  have sx:=Nat.mul_le_mul_left t bound
  have hbot:a*t≤2*z:=by
    apply Nat.le_of_not_lt
    intro fail
    have step:=Nat.mul_le_mul_right l (show 2*z+1≤a*t by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 2 z l,←swap,eq,Nat.add_assoc (2*e),Nat.mul_add t (2*e),Nat.mul_left_comm t 2 e] at step
    omega
  exact ⟨hbot,htop⟩

theorem shape130 (ha:a=5 ∨ a=6) (length:l+2=a+b) (edge:5≤t)
    (scale:r+e=a*b) (eq:r=a*m+h) (hr:0<h) (sm:h<a)
    (bot:a*t≤2*(r-e)) (top:2*(r-e)<a*t+4) (small:t*(3*t+25)<l):
    ∃d s,b+d=2*m ∧ t=2*d+s ∧ shape128 a h s ∧ 8*(d+7)≤m:=by
  have bnd:=Nat.mul_le_mul_left t (show 40≤3*t+25 by omega)
  refine ⟨2*m-b,t-2*(2*m-b),?_⟩
  unfold shape128
  rcases ha with rfl|rfl <;>omega

theorem test130 (ha:a=5 ∨ a=6) (length:l+2=a+b) (edge:5≤t)
    (scale:r+e=a*b) (le:e≤r) (up:(l+t)*e≤r*l)
    (low:r*l<(l+t)*e+2*l+t) (small:t*(3*t+25)<l)
    (modulo:0<r%a):pass a b (l+t) r (half127 a (r/a))=true:=by
  have eq:r=a*(r/a)+r%a:=(Nat.div_add_mod r a).symm
  have sm:r%a<a:=Nat.mod_lt _ (by omega)
  obtain ⟨bot,top⟩:=trunc130 ha length scale le up low small
  obtain ⟨d,s,cost,te,sh,big⟩:=shape130 ha length edge scale eq modulo sm bot top small
  have ce:l+t+2=2*(r/a)+d+s+a:=by omega
  have term:3≤a ∧ 0<l+t ∧ a*b≤2*r ∧ 3*r≤a*(2*b) ∧ 2*r≤a*(l+t):=by
    rcases ha with rfl|rfl <;>omega
  unfold pass
  rw [Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨decide_eq_true term,each126 _ (fun g hg=>rows129 sh big (by omega) eq cost ce hg)⟩,
    each126 _ (fun i hi=>pay127 ha hi (bounds128 sh eq cost hi).1)⟩

#print axioms test130
end RectangularH3.U2Jan.Num120
