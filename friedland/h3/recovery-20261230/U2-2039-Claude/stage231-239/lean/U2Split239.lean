import U2Split238
namespace RectangularH3.U2Jan.Num120
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
variable {a b c r m s n g i j p q d h e l x W:Nat}
variable {T J X H U:Nat} {D B G lo hi:Nat→Nat}

structure Parts239 (a b c r m:Nat) (P Q V:Nat→Nat):Prop where
  bounds:∀i,i<a→m/3≤P i ∧ m/3≤Q i ∧ P i+Q i+1=count a r i ∧ V i≤shared a b r i
  price:∀i,i<a→bill134 a b c r i+V i≤
    r+P i*shared a b r i+shared a b r i+Q (prev a i)*shared a b r (prev a i)+V (prev a i)

theorem Flex.parts (u:Flex a b c r m d H)
    (lo:38≤d) (small:24*(d+1)≤m)
    (vol:c*e≤r*l) (sum:r+e=a*b) (ll:l+2=a+b):
    ∃P Q V:Nat→Nat,Parts239 a b c r m P Q V:=by
  obtain ⟨y,room,pay⟩:=u.balance lo small vol sum ll
  let D:=shared a b r
  let Q:=fun i=>y i/D i
  let V:=fun i=>y i%D i
  let P:=fun i=>count a r i-(Q i+1)
  have cut (i:Nat) (hi:i<a):m/3≤P i ∧ m/3≤Q i ∧ P i+Q i+1=count a r i ∧ V i≤D i:=by
    have h:d≤D i ∧ D i≤d+1:=u.share hi
    have d0:0<D i:=by omega
    have v:=room i hi
    have w:=u.bounds i
    have x:m/3≤Q i:=(Nat.le_div_iff_mul_le d0).mpr (Nat.le_trans (Nat.mul_le_mul_left _ h.2) v.1)
    have z:Q i<m-m/3:=by
      apply (Nat.div_lt_iff_lt_mul d0).mpr
      have e:=Nat.mul_le_mul_left (m-m/3) h.1
      have f:=Nat.mul_le_mul_left (m-m/3) lo
      rw [Nat.mul_comm _ 38] at f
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

theorem ample239 (cap:a≤8) (hd:38≤d) (small:24*(d+1)≤m)
    (gap:d+7≤H) (ell:H-1≤l) (hs:r≤8*(m+1)) (size:m/3≤p):
    r+(a+2*(d+1))≤(p-3*(d+1))*l:=by
  have t:=Nat.mul_le_mul_left (p-3*(d+1)) (show 44≤l by omega)
  rw [Nat.mul_comm _ 44] at t
  omega

#print axioms Flex.parts
#print axioms ample239
end RectangularH3.U2Jan.Num120
