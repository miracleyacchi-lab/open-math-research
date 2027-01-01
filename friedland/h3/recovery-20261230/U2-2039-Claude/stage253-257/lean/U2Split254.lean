import U2Split239
namespace RectangularH3.U2Jan.Num120
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
variable {a b c r m s n g i j p q d h e l x W:Nat}
variable {T J X H U:Nat} {D B G lo hi:Nat→Nat}

def floor254 (m:Nat):Nat:=47*m/100

theorem room254 (lo:216≤d) (small:7*(d+1)≤m):
    floor254 m*(d+1)+4*(3*m)+8≤(m-floor254 m)*d-1:=by
  let z:=floor254 m
  have hz:100*z≤47*m:=by unfold z floor254;omega
  have t:=Nat.mul_le_mul_left (m-z-z) lo
  have e:(m-z)*d=(m-z-z)*d+z*d:=by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
  change z*(d+1)+4*(3*m)+8≤(m-z)*d-1
  rw [Nat.mul_succ,e]
  omega

theorem Flex.balance254 (u:Flex a b c r m d H)
    (lo:216≤d) (small:7*(d+1)≤m)
    (vol:c*e≤r*l) (sum:r+e=a*b) (ll:l+2=a+b):
    ∃y:Nat→Nat,(∀i,i<a→floor254 m*(d+1)≤y i ∧ y i≤(m-floor254 m)*d-1) ∧
      ∀i,i<a→bill134 a b c r i+y i≤offer134 a b r i+y (prev a i):=by
  have p:=u.start
  have w:=u.bands
  have e2:=u.right
  have z:=u.room
  have h:=u.gap
  refine exact238 (by omega) u.last ?_ (room254 lo small) ?_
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


structure Parts254 (a b c r m:Nat) (P Q V:Nat→Nat):Prop where
  bounds:∀i,i<a→floor254 m≤P i ∧ floor254 m≤Q i ∧ P i+Q i+1=count a r i ∧ V i≤shared a b r i
  price:∀i,i<a→bill134 a b c r i+V i≤
    r+P i*shared a b r i+shared a b r i+Q (prev a i)*shared a b r (prev a i)+V (prev a i)

theorem Flex.parts254 (u:Flex a b c r m d H)
    (lo:216≤d) (small:7*(d+1)≤m)
    (vol:c*e≤r*l) (sum:r+e=a*b) (ll:l+2=a+b):
    ∃P Q V:Nat→Nat,Parts254 a b c r m P Q V:=by
  obtain ⟨y,room,pay⟩:=u.balance254 lo small vol sum ll
  let D:=shared a b r
  let Q:=fun i=>y i/D i
  let V:=fun i=>y i%D i
  let P:=fun i=>count a r i-(Q i+1)
  have cut (i:Nat) (hi:i<a):floor254 m≤P i ∧ floor254 m≤Q i ∧ P i+Q i+1=count a r i ∧ V i≤D i:=by
    have h:d≤D i ∧ D i≤d+1:=u.share hi
    have d0:0<D i:=by omega
    have v:=room i hi
    have w:=u.bounds i
    have x:floor254 m≤Q i:=(Nat.le_div_iff_mul_le d0).mpr (Nat.le_trans (Nat.mul_le_mul_left _ h.2) v.1)
    have xx:floor254 m≤m/2:=by unfold floor254;omega
    have z:Q i<m-floor254 m:=by
      apply (Nat.div_lt_iff_lt_mul d0).mpr
      have e:=Nat.mul_le_mul_left (m-floor254 m) h.1
      have f:=Nat.mul_le_mul_left (m-floor254 m) lo
      rw [Nat.mul_comm _ 216] at f
      omega
    have k:V i<D i:=Nat.mod_lt _ d0
    unfold P
    omega
  have eq (i:Nat):Q i*D i+V i=y i:=by
    unfold Q V
    rw [Nat.mul_comm,Nat.div_add_mod]
  refine ⟨P,Q,V,cut,fun i hi=>?_⟩
  have p:=pay i hi
  have e':offer134 a b r i=P i*D i+Q i*D i+D i+r:=by
    change count a r i*D i+r=_
    rw [←(cut i hi).2.2.1,Nat.succ_mul,Nat.add_mul]
  rw [e',←eq i,←eq (prev a i)] at p
  change bill134 a b c r i+V i≤r+P i*D i+D i+Q (prev a i)*D (prev a i)+V (prev a i)
  omega

theorem ample254 (cap:a≤8) (hd:216≤d) (small:7*(d+1)≤m)
    (gap:d+7≤H) (ell:H-1≤l) (hs:r≤8*(m+1)) (size:floor254 m≤p):
    r+(a+2*(d+1))≤(p-3*(d+1))*l:=by
  unfold floor254 at size
  have t:=Nat.mul_le_mul_left (p-3*(d+1)) (show 222≤l by omega)
  rw [Nat.mul_comm _ 222] at t
  omega


#print axioms Flex.parts254
#print axioms ample254
end RectangularH3.U2Jan.Num120
