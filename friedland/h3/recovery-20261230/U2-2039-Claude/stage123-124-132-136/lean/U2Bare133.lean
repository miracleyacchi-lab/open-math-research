import U2Bare132
namespace RectangularH3.U2Jan.Num120
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
variable {a b c r m s n g i j p q d h e l x W:Nat}
variable {T J:Nat} {D B G lo hi:Nat→Nat}

theorem congr133 {u v:Nat→Nat} (eq:∀i,i<n→u i=v i):
    sumV u n=sumV v n:=by
  exact Nat.le_antisymm (mono126 fun i hi=>Nat.le_of_eq (eq i hi))
    (mono126 fun i hi=>Nat.le_of_eq (eq i hi).symm)

theorem shift133 (u:Nat→Nat) (n:Nat):
    sumV (fun i=>u (i+1)) n+u 0=sumV u n+u n:=by
  induction n with
  | zero=>rfl
  | succ k ih=>rw [sumV,sumV];omega

theorem next133 (u:Nat→Nat) (ha:0<a):
    sumV (fun i=>u (next a i)) a=sumV u a:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:a≠0)
  have e:=congr133 (n:=k) (u:=fun i=>u (next (k+1) i)) (v:=fun i=>u (i+1)) (by
    intro i hi
    unfold next
    rw [if_pos (by omega)])
  rw [sumV,e,sumV,show next (k+1) k=0 by unfold next;rw [if_neg (by omega)]]
  exact shift133 u k

theorem prev133 (u:Nat→Nat) (ha:0<a):
    sumV (fun i=>u (prev a i)) a=sumV u a:=by
  rw [←next133 (fun i=>u (prev a i)) ha]
  refine congr133 (fun i hi=>congrArg u ?_)
  unfold prev next
  split <;>split <;>omega

theorem total133 (r:Nat) (ha:0<a):sumV (count a r) a=r:=by
  have e (n:Nat):sumV (count a r) n=n*r/a:=by
    induction n with
    | zero=>simp [sumV]
    | succ k ih=>
      rw [sumV,ih,count]
      have le:k*r/a≤(k+1)*r/a:=Nat.div_le_div_right (Nat.mul_le_mul_right r (Nat.le_succ _))
      omega
  rw [e,Nat.mul_div_cancel_left r ha]

theorem factorL133 (u:Nat→Nat) (w:Nat):
    sumV (fun i=>w*u i) n=w*sumV u n:=by
  rw [Nat.mul_comm w (sumV u n),←factor126]
  exact congr133 fun i _=>Nat.mul_comm _ _

theorem trade133 {y z:Nat} (lo:b≤x+y) (hi:x≤b) (up:x+z≤c):
    (b-x)*(c-(x+z))+c*x+b*z+x*y=b*c+x*(x+y-b)+z*x:=by
  have v:=congrArg (fun t=>x*t) (Nat.sub_add_cancel lo)
  have w:=congrArg (fun t=>b*t) (Nat.sub_add_cancel up)
  have r0:=congrArg (fun t=>x*t) (Nat.sub_add_cancel up)
  have u:=congrArg (fun t=>t*(c-(x+z))) (Nat.sub_add_cancel hi)
  rw [Nat.mul_add,Nat.mul_add x x y,Nat.mul_comm x b] at v
  rw [Nat.mul_add,Nat.mul_add b x z] at w
  rw [Nat.mul_add,Nat.mul_add x x z,Nat.mul_comm x c,Nat.mul_comm x z] at r0
  rw [Nat.add_mul] at u
  omega
#print axioms trade133
end RectangularH3.U2Jan.Num120
