import U2Flex168
namespace RectangularH3.U2Jan.Num120
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
variable {a b c r m s n g i j p q d h e l x W:Nat}
variable {T J X H U:Nat} {D B G lo hi:Nat→Nat}

theorem exact238 (ha:0<a) (cap:a≤8) (osc:osc135 B G a X)
    (room:p+4*X+8≤q) (total:sumV G a≤sumV B a):
    ∃y:Nat→Nat,(∀i,i<a→p≤y i ∧ y i≤q) ∧
      ∀i,i<a→G i+y i≤B i+y (prev a i):=by
  let j:=(sumV B a-sumV G a)/a
  have mid:j*a≤sumV B a-sumV G a:=Nat.div_mul_le_self _ _
  have high:sumV B a-sumV G a<(j+1)*a:=(Nat.div_lt_iff_lt_mul ha).mp
    (show (sumV B a-sumV G a)/a<j+1 from Nat.lt_succ_self j)
  rw [Nat.mul_comm j] at mid
  rw [Nat.mul_comm (j+1)] at high
  let T:=p+2*X
  have pre (i:Nat) (hi:i<a):=
    tight161 (n:=i+1) ha cap hi osc
      (show sumV G a+a*j≤sumV B a by omega)
      (show sumV B a<sumV G a+a*(j+1) by omega)
  have f:Flow132 (fun _=>1) B G (fun _=>p) (fun _=>q) a T j:=by
    refine ⟨fun _ _=>Nat.zero_lt_one,fun _ _=>Nat.succ_le_succ (Nat.zero_le j),by omega,?_,?_⟩
    · intro i hi
      have v:=pre i hi
      unfold T
      rw [Nat.mul_one]
      omega
    intro i hi
    have v:=pre i hi
    unfold T
    rw [Nat.mul_one]
    omega
  exact ⟨_,fun _ h=>room132 f h,fun _ h=>by simpa only [Nat.mul_one] using balance132 f h⟩

theorem room238 (lo:38≤d) (small:24*(d+1)≤m):
    (m/3)*(d+1)+4*(3*m)+8≤(m-m/3)*d-1:=by
  have t:=Nat.mul_le_mul_right (m/3) lo
  have z: (m/3)*d+(m/3)*d≤(m-m/3)*d:=by rw [←Nat.add_mul];exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_comm d] at t
  rw [Nat.mul_succ]
  omega

theorem Flex.balance (u:Flex a b c r m d H)
    (lo:38≤d) (small:24*(d+1)≤m)
    (vol:c*e≤r*l) (sum:r+e=a*b) (ll:l+2=a+b):
    ∃y:Nat→Nat,(∀i,i<a→m/3*(d+1)≤y i ∧ y i≤(m-m/3)*d-1) ∧
      ∀i,i<a→bill134 a b c r i+y i≤offer134 a b r i+y (prev a i):=by
  have p:=u.start
  have w:=u.bands
  have e2:=u.right
  have z:=u.room
  have h:=u.gap
  refine exact238 (by omega) u.last ?_ (room238 lo small) ?_
  · intro i hi j hj
    have v:=u.give hi hj
    have t:=u.ask (dest164 hj) (dest164 hi)
    unfold bill134
    omega
  have v:=global134 (J:=0) (by omega) sum ll (by simpa using vol)
    (fun i _=>by have x:=u.bounds i;have y:=u.bounds (next a i);omega)
    (fun i _=>by have x:=u.bounds i;omega)
    (fun i hi=>by have x:=u.widths hi;omega)
  simpa using v

#print axioms Flex.balance
end RectangularH3.U2Jan.Num120
