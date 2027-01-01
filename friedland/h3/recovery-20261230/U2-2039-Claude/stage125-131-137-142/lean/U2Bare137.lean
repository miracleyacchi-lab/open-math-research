import U2Bare134
import U2Bare136
namespace RectangularH3.U2Jan.Num120
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
variable {a b c r m s n g i j p q d h e l x W:Nat}
variable {T J:Nat} {D B G lo hi:Nat→Nat}
variable {H:Nat}

structure Strip137 (a b c r m d H:Nat):Prop where
  start:5≤a
  last:a≤8
  big:240≤d
  size:16*(d+5)≤m
  room:12*H≤m
  gap:d+6≤H
  left:b+d=2*m
  right:c=2*m+H
  cut:m=r/a

namespace Strip137
variable (s0:Strip137 a b c r m d H)
include s0
theorem bounds (i:Nat):m≤count a r i ∧ count a r i≤m+1:=by
  have p:=s0.start
  have ha:0<a:=by omega
  have e:r=a*m+r%a:=by rw [s0.cut,Nat.div_add_mod]
  rw [val128 ha e]
  have h:r%a<a:=Nat.mod_lt r ha
  have u:i*(r%a)<(i*(r%a)/a+1)*a:=(Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self _)
  have v:(i+1)*(r%a)/a<i*(r%a)/a+2:=by
    apply (Nat.div_lt_iff_lt_mul ha).mpr
    rw [Nat.succ_mul i (r%a),show i*(r%a)/a+2=i*(r%a)/a+1+1 by omega,Nat.succ_mul _ a]
    omega
  unfold count
  omega

theorem share (i:Nat):d≤shared a b r i ∧ shared a b r i≤d+2:=by
  have u:=s0.bounds i
  have v:=s0.bounds (next a i)
  have e:=s0.left
  unfold shared
  omega

theorem height (g:Nat):H-2≤ell a c r g ∧ ell a c r g≤H ∧
    b-(m+1)≤K a b r g ∧ K a b r g≤b-m:=by
  have u:=s0.bounds g
  have v:=s0.bounds (prev a g)
  have e:=s0.right
  unfold ell K
  omega

theorem osc1 (i j:Nat):offer134 a b r i≤offer134 a b r j+3*m:=by
  have w:=s0.size
  have u:=Nat.mul_le_mul (s0.bounds i).2 (s0.share i).2
  have v:=Nat.mul_le_mul (s0.bounds j).1 (s0.share j).1
  rw [Nat.add_mul,Nat.mul_add m d 2,Nat.one_mul] at u
  unfold offer134
  omega

theorem osc2 (i j:Nat):want134 a b c r i≤want134 a b c r j+3*m:=by
  have w:=s0.size
  have p:=s0.left
  have z:=s0.room
  have y:=s0.gap
  obtain ⟨_,li,_,ki⟩:=s0.height i
  obtain ⟨lj,_,kj,_⟩:=s0.height j
  have u:=Nat.mul_le_mul ki li
  have v:=Nat.mul_le_mul kj lj
  have e:(b-m)*H=(b-(m+1))*(H-2)+(b-(m+1))*2+H:=by
    rw [←Nat.mul_add,Nat.sub_add_cancel (show 2≤H by omega),←Nat.succ_mul]
    rw [show (b-(m+1)).succ=b-m by omega]
  have i1:=s0.bounds i
  have i2:=s0.bounds (prev a i)
  have j1:=s0.bounds j
  have j2:=s0.bounds (prev a j)
  unfold want134
  omega

theorem choose (vol:c*e+a*(d+1)≤r*l) (sum:r+e=a*b) (ll:l+2=a+b):
    ∃q:Nat→Nat,(∀i,i<a→m/4≤q i ∧ q i≤m-m/4) ∧
      ∀i,i<a→bill134 a b c r i+q i*shared a b r i≤
        offer134 a b r i+q (prev a i)*shared a b r (prev a i):=by
  have w:=s0.size
  have e1:=s0.left
  have e2:=s0.right
  have g:=s0.gap
  have p:=s0.start
  refine smooth136 (by omega) s0.last s0.big s0.size (fun i _=>s0.share i) ?_ ?_
  · intro i _ j _
    have u:=s0.osc1 i j
    have v:=s0.osc2 (dest134 a j) (dest134 a i)
    unfold bill134
    omega
  refine global134 (by omega) sum ll vol ?_ ?_ ?_
  · intro i _
    have x:=s0.bounds i
    have y:=s0.bounds (next a i)
    omega
  · intro i _
    have x:=s0.bounds i
    omega
  intro i _
  have x:=s0.bounds i
  have y:=s0.bounds (prev a i)
  omega

#print axioms choose
end Strip137
end RectangularH3.U2Jan.Num120
