import Tight1010
namespace U2Bounds
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 90000
variable {a b d e m s t v : ℕ}

theorem either1010 (ab:4*a≤b) (scale:10*d≤b) (hd:0<d) (he:e+2=a+b+d) (ee:d*d≤e)
    (lo:3≤s) (hi:3≤t) (dt:d=s+t) (ne:s≠t) (rs:s=e%d)
    (price:e≤(e/d-slots d)*(d+(a-3))) :
    sender1009 a b d e ∨ receiver1009 a b d e := by
  let m:=e/d
  have dm:d≤m:=(Nat.le_div_iff_mul_le (by omega:0<d)).mpr ee
  have sm:d*m≤e:=Nat.mul_div_le e d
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

theorem pocket1010 (hd:0<d) (ee:d*d≤e)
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


def roof1010 (d v:ℕ) : ℕ :=
  let n:=slots d
  max (v*(v-2+d)*d) ((n+1+((n+1)*d-1)/(v-2))*d)

theorem roofProof (hd:0<d) (large:e<a*(a-2+d)*d)
    (pocket:d*d≤e → (e/d-slots d)*(a-3)<(slots d+1)*d)
    (hv:3≤v) : e<roof1010 d v := by
  unfold roof1010
  by_cases h:a≤v
  · have w:=Nat.mul_le_mul (Nat.mul_le_mul h (show a-2+d≤v-2+d by omega)) (Nat.le_refl d)
    exact lt_of_lt_of_le (lt_of_lt_of_le large w) (le_max_left _ _)
  by_cases ee:d*d≤e
  · have q:=pocket ee
    have s:=Nat.mul_le_mul_left (e/d-slots d) (show v-2≤a-3 by omega)
    have k: e/d-slots d≤((slots d+1)*d-1)/(v-2):=
      (Nat.le_div_iff_mul_le (by omega:0<v-2)).mpr (by omega)
    have w:e<(slots d+1+((slots d+1)*d-1)/(v-2))*d:=
      (Nat.div_lt_iff_lt_mul hd).mp (by omega)
    exact lt_of_lt_of_le w (le_max_right _ _)
  have w:=Nat.mul_le_mul (show 1≤v by omega) (show d≤v-2+d by omega)
  rw [one_mul] at w
  have z:=Nat.mul_le_mul_right d w
  exact lt_of_lt_of_le (lt_of_lt_of_le (lt_of_not_ge ee) z) (le_max_left _ _)

theorem monoSlots (d D:ℕ) (h:d≤D) (v:ℕ) : roof1010 d v≤roof1010 D v := by
  have m:slots d+1≤slots D+1:=by unfold slots;omega
  unfold roof1010
  apply max_le_max
  · exact Nat.mul_le_mul (Nat.mul_le_mul_left v (by omega)) h
  exact Nat.mul_le_mul (Nat.add_le_add m
    (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul m h) 1))) h

end U2Bounds

namespace RectangularH3.Reduction980
open Backwards107 Backwards107.YearEnd Upper.Ridge
set_option Elab.async false
set_option maxHeartbeats 12500000
set_option maxRecDepth 90000


def broad1010 (a b c:ℕ):Prop:=
  let e:=deficit a b c
  let d:=e-L a b
  5≤a → 150≤b → (4*a≤b ∨ (3500≤b ∧ 16≤d)) →
    (∀v:ℕ, 3≤v → e<U2Bounds.roof1010 d v) ∧
      (d*d≤e → (e/d-U2Bounds.slots d)*(a-3)<(U2Bounds.slots d+1)*d)

theorem broadProof {a b c:ℕ} (p:Charge101.unmet Unified93.second a b c)
    (none:¬matched1010 a b c) : broad1010 a b c := by
  let e:=deficit a b c
  let d:=e-L a b
  let s:=e%d
  let m:=e/d
  have w : Checked49.two a b c := p.1.1.1.1.1
  have tight : Checked48.tightSecond a b c := w.1.1
  have z : Checked47.left2 a b c := tight.1.1
  have old : Checked42.second a b c := z.1.1
  have basic : U2Sector40.residual40 a b c := old.1.1.1.2
  have rim : ¬U2Sector40.covered42 a b c := fun h => old.1.2 (.inl h)
  intro ha hb sector
  have hd:2≤d:=basic.1
  have ab:4*a≤b:=by
    have w0:=basic.2.2.2.1
    change b<3500 ∨ 4*a<b ∨ d<16 at w0
    change 4*a≤b ∨ (3500≤b ∧ 16≤d) at sector
    omega
  have dp:0<d:=by omega
  have de:L a b+d=e:=by unfold d;omega
  have he:e+2=a+b+d:=by unfold L at de;omega
  have large:e<a*(a-2+d)*d:=by
    by_contra! f
    exact rim ⟨ha,show 2≤d by omega,.inl f⟩
  have pocket (ee:d*d≤e):(m-U2Bounds.slots d)*(a-3)<(U2Bounds.slots d+1)*d:=by
    apply U2Bounds.pocket1010 dp ee
    by_contra! price
    have dd:10*d≤b:=by
      by_cases small:d≤15
      · omega
      have h:=Nat.mul_le_mul_right d (show 16≤d by omega)
      omega
    obtain ⟨_,lo,hi,_⟩:=(shortSecond_of_raw p ha).2.2 ab (by omega) dd ee
    change a-2≤s at lo
    change s+(a-2)≤d at hi
    have dm:d≤m:=(Nat.le_div_iff_mul_le dp).mpr ee
    have rem:s≤(a-3)*m:=by
      have u:=Nat.mul_le_mul_right m (show 1≤a-3 by omega)
      omega
    have gcd:Nat.gcd d e=1:=by
      have pos:=Nat.gcd_pos_of_pos_left e dp
      by_contra! n
      exact rim ⟨ha,hd,.inr ⟨by omega,rem,.inl (show 2≤Nat.gcd d e by omega)⟩⟩
    have ne:s≠d-s:=by
      intro h
      have dv:s∣d:=⟨2,by omega⟩
      have u:=Rim994.noDivisor gcd (show s=e%d from rfl) dv (dvd_refl s)
      omega
    apply none
    refine ⟨ha,dp,?_,?_,?_⟩
    · change d<b-a+2;omega
    · change s<m;omega
    exact U2Bounds.either1010 ab dd dp he ee (by omega:3≤s) (by omega:3≤d-s)
      (by omega) ne rfl price
  exact ⟨fun v hv=>U2Bounds.roofProof dp large pocket hv,pocket⟩

def roofSector : Prop := RootPortSecond198 (fun a b c =>
    Charge101.unmet Unified93.second a b c ∧ ¬broad1010 a b c)

theorem closeRoof (x:Pay1005) (y:Pay1008) : roofSector := by
  intro a b c st p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  by_contra bad
  exact p.1.2 (broadProof p.1.1 (fun h=>bad (matchedGrid1010 x y st h)))

def mediumSector : Prop := RootPortSecond198 (fun a b c =>
    Charge101.unmet Unified93.second a b c ∧ 5≤a ∧ 3500≤b ∧
    (4*a≤b ∨ 16≤deficit a b c-L a b) ∧ deficit a b c-L a b≤24)

theorem closeMedium (x:Pay1005) (y:Pay1008) : mediumSector := by
  intro a b c st p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨raw,ha,hb,sector,small⟩:=p.1
  by_contra bad
  have k:=(broadProof raw (fun h=>bad (matchedGrid1010 x y st h)) ha (by omega)
    (by omega)).1 5 (by decide)
  have v:=U2Bounds.monoSlots _ _ small 5
  have val:U2Bounds.roof1010 24 5=3432:=by decide +kernel
  have w : Checked49.two a b c := raw.1.1.1.1.1
  have tight : Checked48.tightSecond a b c := w.1.1
  have z : Checked47.left2 a b c := tight.1.1
  have old : Checked42.second a b c := z.1.1
  have basic : U2Sector40.residual40 a b c := old.1.1.1.2
  have pos:2≤deficit a b c-L a b:=basic.1
  unfold L at pos k v
  omega

def originalSecond : Prop :=
  RootPortSecond198 (Charge101.unmet Unified93.second)

def leftSecond : Prop :=
  RootPortSecond198 (fun a b c =>
    ((((thin (Charge101.unmet Unified93.second) a b c ∧ shortSecond a b c) ∧ tighter996 a b c) ∧
     sharp1002 a b c) ∧ sharp1010 a b c) ∧ broad1010 a b c)

def secondEquivalence : Prop := originalSecond ↔ leftSecond

theorem project1010 (pay:Pay1001) (x:Pay1005) (y:Pay1008) : secondEquivalence := by
  refine (thinSecond (Charge101.unmet Unified93.second)).trans ?_
  constructor
  · intro g a b c st p
    exact g st ⟨p.1.1.1.1.1.1,p.2⟩
  intro g a b c st p lim edge t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 hh
  by_contra bad
  have raw:=p.1.1.1
  have h:=gain1002 pay st raw bad
  have k:=gain1010 x y st raw hh h bad
  exact bad (g st ⟨⟨⟨⟨⟨⟨p.1,shortSecond_of_raw raw⟩,needed996 st raw hh⟩,h⟩,k⟩,broadProof raw k.1⟩,p.2⟩
    lim edge t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 hh)

def secondOutside : Prop :=
  RootPortSecond198 (fun a b c =>
    Charge101.unmet Unified93.second a b c ∧ ¬sharp1010 a b c)

theorem outside1010 (pay:Pay1001) (x:Pay1005) (y:Pay1008) : secondOutside := by
  intro a b c st p _ _ _ _ _ _ _ _ _ _ _ _ _ _ hh
  by_contra bad
  exact p.1.2 (gain1010 x y st p.1.1 hh (gain1002 pay st p.1.1 bad) bad)

def left1011 : Prop := leftSecond ∧
  Box193 (beyond Unified109.finiteA) ∧ Box193 (beyond (Charge101.unmetBox Unified93.fb))

theorem finalStep (pay:Pay1001) (x:Pay1005) (y:Pay1008) : lastThree ↔ left1011 := by
  refine (equiv1010 pay x y).trans (and_congr ?_ Iff.rfl)
  constructor
  · intro g a b c st p
    exact g st ⟨p.1.1,p.2⟩
  intro g a b c st p
  exact g st ⟨⟨p.1,broadProof p.1.1.1.1.1.1.1 p.1.2.1⟩,p.2⟩

#print axioms finalStep
#print axioms closeRoof
#print axioms closeMedium
#print axioms project1010
#print axioms outside1010
end RectangularH3.Reduction980
