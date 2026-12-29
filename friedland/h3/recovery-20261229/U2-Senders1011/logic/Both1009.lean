import Init
namespace U2Bounds
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
variable {a b d e m s t r h : Nat}

def slots (d:Nat):Nat:=(2*d-3)/3

def sender1009 (a b d e:Nat) : Prop :=
  let m:=e/d
  let s:=e%d
  ∃ k t z:Nat, 2≤t ∧ d=s+t ∧ s=k*t+(z+1) ∧ k+(t+z)≤m ∧
    e≤(m+1-(t+z))*(d+(a-3)) ∧ (k+2)*m+k+1≤b

def receiver1009 (a b d e:Nat) : Prop :=
  let m:=e/d
  let s:=e%d
  ∃ p t z:Nat, 0<t ∧ s=z+1 ∧ d=s+p*s+t ∧ t+z≤m ∧
    e≤(m-(t+z))*(d+(a-3)) ∧ (p+2)*m+1≤b

theorem zeroGap {x y:Nat} (hy:3≤y) (xy:y<x) (de:d=x+y) :
    ∃k z:Nat, x=k*y+(z+1) ∧ k+(y+z)≤d ∧ y+z≤slots d ∧ 2*(k+2)≤d := by
  let k:=(x-1)/y
  let z:=(x-1)%y
  have v:=Nat.div_add_mod (x-1) y
  rw[Nat.mul_comm] at v
  change k*y+z=x-1 at v
  have r:z<y:=Nat.mod_lt _ (by omega)
  have kp:1≤k:=(Nat.le_div_iff_mul_le (by omega:0<y)).mpr (by omega)
  have w:=Nat.mul_le_mul_right y kp
  have w':=Nat.mul_le_mul_left k hy
  refine ⟨k,z,by omega,by omega,?_,by omega⟩
  unfold slots
  omega

theorem either1009 (ab:4*a≤b) (hd:54≤d) (he:e+2=a+b+d) (ee:d*d≤e)
    (lo:3≤s) (hi:3≤t) (dt:d=s+t) (ne:s≠t) (rs:s=e%d)
    (price:e≤(e/d-slots d)*(d+(a-3))) :
    sender1009 a b d e ∨ receiver1009 a b d e := by
  let m:=e/d
  have dm:d≤m:=(Nat.le_div_iff_mul_le (by omega:0<d)).mpr ee
  have sm:d*m≤e:=Nat.mul_div_le e d
  have scale:=Nat.mul_le_mul_right d hd
  have width (k:Nat) (h:2*(k+2)≤d):(k+2)*m+k+1≤b:=by
    have v:=Nat.mul_le_mul_right m h
    rw [Nat.mul_assoc] at v
    omega
  by_cases st:t<s
  · obtain ⟨k,z,eq,fit,n,w⟩:=zeroGap hi st dt
    left
    refine ⟨k,t,z,by omega,by omega,by omega,?_,?_,width k w⟩
    · exact Nat.le_trans fit dm
    exact Nat.le_trans price (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨p,z,eq,fit,n,w⟩:=zeroGap lo (show s<t by omega) (show d=t+s by omega)
  right
  refine ⟨p,z+1,s-1,by omega,by omega,by rw [←rs];omega,?_,?_,?_⟩
  · change z+1+(s-1)≤m;omega
  · exact Nat.le_trans price (Nat.mul_le_mul_right _ (by omega))
  · change (p+2)*m+1≤b
    have q:=width p w
    omega

theorem pocket1009 (hd:54≤d) (ee:d*d≤e)
    (miss:(e/d-slots d)*(d+(a-3))<e) :
    (e/d-slots d)*(a-3)<(slots d+1)*d:=by
  let u:=slots d
  let x:=e/d-u
  have dm:=(Nat.le_div_iff_mul_le (by omega:0<d)).mpr ee
  have small:u≤d:=by unfold u slots;omega
  have v:=congrArg (fun i=>i*d) (show x+u=e/d by unfold x;omega)
  change (x+u)*d=e/d*d at v
  rw[Nat.add_mul] at v
  have q:=Nat.div_add_mod e d
  rw[Nat.mul_comm] at q
  have r:=Nat.mod_lt e (show 0<d by omega)
  change x*(d+(a-3))<e at miss
  change x*(a-3)<(u+1)*d
  rw[Nat.mul_add] at miss
  rw[Nat.add_mul,Nat.one_mul]
  omega

theorem lastFour (ha:5≤a) (hb:25000≤b) (hd:54≤d) (hp:d≤57)
    (he:e+2=a+b+d) (large:e<a*(a-2+d)*d)
    (price:(e/d-slots d)*(a-3)<(slots d+1)*d)
    (id:r+a*(a-2+d)=(a-1)*e) (cost:d*r≤e*h)
    (miss:∀p q:Nat,0<q → p≤b → p*d≤q*e → q*r≤p*h → False) : False := by
  have ge:8≤a:=by
    apply Classical.byContradiction
    intro h
    have w:=Nat.mul_le_mul (Nat.mul_le_mul (show a≤7 by omega)
      (show a-2+d≤62 by omega)) hp
    omega
  have bound:slots d≤37:=by unfold slots;omega
  have small:=Nat.mul_le_mul (show slots d+1≤38 by omega) hp
  have lo:439≤e/d:=by
    apply (Nat.le_div_iff_mul_le (by omega:0<d)).mpr
    omega
  have eq:a=8:=by
    apply Classical.byContradiction
    intro h
    have w:=Nat.mul_le_mul (show 402≤e/d-slots d by omega) (show 6≤a-3 by omega)
    omega
  subst a
  have lim:e/d≤470:=by omega
  have cases:d=54 ∨ d=55 ∨ d=56 ∨ d=57:=by omega
  have h0:7*d-1≤h:=by
    apply Classical.byContradiction
    intro n
    have w:=Nat.mul_le_mul_left e (show h≤7*d-2 by omega)
    rcases cases with i|i|i|i <;> subst d <;> omega
  have p:=Nat.mul_le_mul_left (e-(e/d+1)) h0
  apply miss (e-(e/d+1)) (d-1) (by omega) (by omega)
  · rcases cases with i|i|i|i <;> subst d <;> omega
  · rcases cases with i|i|i|i <;> subst d <;> omega
#print axioms either1009
#print axioms pocket1009
#print axioms lastFour
end U2Bounds
