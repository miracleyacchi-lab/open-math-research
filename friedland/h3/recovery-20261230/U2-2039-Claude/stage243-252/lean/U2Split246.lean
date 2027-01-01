import U2Split239
namespace RectangularH3.U2Jan.Num120
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
variable {a b c r m s n g i j p q d h e l x W:Nat}
variable {T J X H U:Nat} {D B G lo hi:Nat→Nat}
structure Shift (a b c r m d H:Nat):Prop where
  up:Flex a b (c+4) r m d (H+4)
  gap:d+3≤H
  right:c=b+d+H

namespace Shift
theorem height (u:Shift a b c r m d H) (hg:g<a):
    H-1≤ell a c r g ∧ ell a c r g≤H ∧ b-(m+1)≤K a b r g ∧ K a b r g≤b-m:=by
  have z:=u.up.height hg
  have k:=u.gap
  unfold ell at z ⊢
  omega

theorem ask (u:Shift a b c r m d H) (hi:i<a) (hj:j<a):want134 a b c r i≤want134 a b c r j+(m+H+1):=by
  have w:=u.up.bands
  have p:=u.up.pos
  have l:=u.up.room
  have h:=u.gap
  have x:=u.up.widths hi
  have y:=u.up.widths hj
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


theorem balance (u:Shift a b c r m d H)
    (lo:38≤d) (small:24*(d+1)≤m)
    (vol:c*e≤r*l) (sum:r+e=a*b) (ll:l+2=a+b):
    ∃y:Nat→Nat,(∀i,i<a→m/3*(d+1)≤y i ∧ y i≤(m-m/3)*d-1) ∧
      ∀i,i<a→bill134 a b c r i+y i≤offer134 a b r i+y (prev a i):=by
  have p:=u.up.start
  have w:=u.up.bands
  have e2:=u.right
  have z:=u.up.room
  have h:=u.gap
  refine exact238 (by omega) u.up.last ?_ (room238 lo small) ?_
  · intro i hi j hj
    have v:=u.up.give hi hj
    have t:=u.ask (dest164 hj) (dest164 hi)
    unfold bill134
    omega
  have v:=global134 (J:=0) (by omega) sum ll (by simpa using vol)
    (fun i _=>by have x:=u.up.bounds i;have y:=u.up.bounds (next a i);omega)
    (fun i _=>by have x:=u.up.bounds i;omega)
    (fun i hi=>by have x:=u.up.widths hi;omega)
  simpa using v


theorem parts (u:Shift a b c r m d H)
    (lo:38≤d) (small:24*(d+1)≤m)
    (vol:c*e≤r*l) (sum:r+e=a*b) (ll:l+2=a+b):
    ∃P Q V:Nat→Nat,Parts239 a b c r m P Q V:=by
  obtain ⟨y,room,pay⟩:=u.balance lo small vol sum ll
  let D:=shared a b r
  let Q:=fun i=>y i/D i
  let V:=fun i=>y i%D i
  let P:=fun i=>count a r i-(Q i+1)
  have cut (i:Nat) (hi:i<a):m/3≤P i ∧ m/3≤Q i ∧ P i+Q i+1=count a r i ∧ V i≤D i:=by
    have h:d≤D i ∧ D i≤d+1:=u.up.share hi
    have d0:0<D i:=by omega
    have v:=room i hi
    have w:=u.up.bounds i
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

theorem ample246 (cap:a≤8) (hd:38≤d) (small:24*(d+1)≤m)
    (gap:d+3≤H) (ell:H-1≤l) (hs:r≤8*(m+1)) (size:m/3≤p):
    r+(a+2*(d+1))≤(p-3*(d+1))*l:=by
  have t:=Nat.mul_le_mul_left (p-3*(d+1)) (show 40≤l by omega)
  rw [Nat.mul_comm _ 40] at t
  omega


#print axioms parts
#print axioms ample246
end Shift
end RectangularH3.U2Jan.Num120
