import Reduce1002
import Both1009
namespace RectangularH3.Reduction980
open Backwards107 Backwards107.YearEnd Upper.Ridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 110000

def Pay1005 : Prop := ∀ {a b c d k t z:ℕ}, Strict a b c → 5≤a →
    deficit a b c=L a b+d →
    2≤t → d=deficit a b c%d+t → deficit a b c%d=k*t+(z+1) →
    d<b-a+2 → deficit a b c%d<deficit a b c/d →
    k+(t+z)≤deficit a b c/d →
    deficit a b c≤(deficit a b c/d+1-(t+z))*(d+(a-3)) →
    (k+2)*(deficit a b c/d)+k+1≤b → GridSpan a b c (expected a b c)


def Pay1008 : Prop := ∀ {a b c d p t z:ℕ}, Strict a b c → 5≤a →
    deficit a b c=L a b+d → 0<t →
    deficit a b c%d=z+1 →
    d=deficit a b c%d+p*(deficit a b c%d)+t →
    d<b-a+2 → deficit a b c%d<deficit a b c/d →
    t+z≤deficit a b c/d →
    deficit a b c≤(deficit a b c/d-(t+z))*(d+(a-3)) →
    (p+2)*(deficit a b c/d)+1≤b → GridSpan a b c (expected a b c)

def matched1010 (a b c:ℕ):Prop:=
  let e:=deficit a b c
  let d:=e-L a b
  5≤a ∧ 0<d ∧ d<b-a+2 ∧ e%d<e/d ∧
    (U2Bounds.sender1009 a b d e ∨ U2Bounds.receiver1009 a b d e)

theorem matchedGrid1010 (x:Pay1005) (y:Pay1008) {a b c:ℕ} (st:Strict a b c)
    (hit:matched1010 a b c) : GridSpan a b c (expected a b c) := by
  let e:=deficit a b c
  let d:=e-L a b
  obtain ⟨ha,hd,small,sm,h⟩:=hit
  have eq:e=L a b+d:=by change 0<d at hd;unfold d at hd ⊢;omega
  rcases h with ⟨k,t,z,tp,dt,sk,slot,pay,width⟩ | ⟨p,t,z,tp,sz,dt,slot,pay,width⟩
  · exact x st ha eq tp dt sk small sm slot pay width
  exact y st ha eq tp sz dt small sm slot pay width

def sharp1010 (a b c:ℕ) : Prop :=
  let e:=deficit a b c
  let d:=e-L a b
  ¬ matched1010 a b c ∧ (5≤a → 25000≤b → 58≤d ∧
    (d*d≤e → (e/d-U2Bounds.slots d)*(a-3)<(U2Bounds.slots d+1)*d))

theorem gain1010 (x:Pay1005) (y:Pay1008) {a b c:ℕ} (st:Strict a b c)
    (p:Charge101.unmet Unified93.second a b c)
    (hh:CurrentP71.hard a b c (expected a b c)) (oldSave:sharp1002 a b c)
    (no:¬GridSpan a b c (expected a b c)) : sharp1010 a b c := by
  have none:¬matched1010 a b c:=fun h=>no (matchedGrid1010 x y st h)
  refine ⟨none,?_⟩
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
  intro ha wide
  have tight0:=needed996 st p hh ha wide
  have hd:54≤d:=(oldSave ha (by omega) (by have h:=tight0.1;omega)
    (.inr (by omega))).2.2 wide
  have ab:4*a≤b:=by have :=basic.2.2.1;omega
  have de:L a b+d=e:=by unfold d;omega
  have he:e+2=a+b+d:=by unfold L at de;omega
  have large:e<a*(a-2+d)*d:=by
    by_contra! f
    exact rim ⟨ha,show 2≤d by omega,.inl f⟩
  have pocket (ee:d*d≤e):(m-U2Bounds.slots d)*(a-3)<(U2Bounds.slots d+1)*d:=by
    apply U2Bounds.pocket1009 hd ee
    by_contra! price
    have dd:10*d≤b:=by
      have h:=Nat.mul_le_mul_right d hd
      omega
    obtain ⟨_,lo,hi,_⟩:=(shortSecond_of_raw p ha).2.2 ab (by omega) dd ee
    change a-2≤s at lo
    change s+(a-2)≤d at hi
    have gcd:Nat.gcd d e=1:=(tight0.2.2 dd ee).2.2.2.1
    have ne:s≠d-s:=by
      intro h
      have dv:s∣d:=⟨2,by omega⟩
      have u:=Rim994.noDivisor gcd (show s=e%d from rfl) dv (dvd_refl s)
      omega
    have dm:d≤m:=(Nat.le_div_iff_mul_le (by omega:0<d)).mpr ee
    apply none
    refine ⟨ha,?_,?_,?_,?_⟩
    · change 0<d;omega
    · change d<b-a+2;omega
    · change s<m;omega
    exact U2Bounds.either1009 ab hd he ee (by omega:3≤s) (by omega:3≤d-s)
      (by omega) ne rfl price
  refine ⟨?_,pocket⟩
  change 58≤d
  by_contra! short
  have ee:d*d≤e:=by
    have q:=Nat.mul_le_mul (show d≤57 by omega) (show d≤57 by omega)
    omega
  have ep:0<e:=by omega
  have dp:0<d:=by omega
  have by2:e≤2*b:=by omega
  have rem:s≤(a-3)*m:=by
    have dm:=(Nat.le_div_iff_mul_le dp).mpr ee
    have u:=Nat.mul_le_mul_right m (show 1≤a-3 by omega)
    have v:=Nat.mod_lt e dp
    change d≤m at dm
    change s<d at v
    omega
  let r:=expected a b c
  have block : ¬Gale.U2NativeWidthTest1225 b d e (r-c) r:=fun h =>
    old.1.2 (.inr ⟨ha,show 2≤d by omega,by2,rem,.inr h⟩)
  obtain ⟨re,bill,_⟩:=volume st.first st.ordered₁ ep
  change r+e=a*b at re
  change c*e≤r*L a b at bill
  have rp:0<r:=by
    have h:=Nat.mul_le_mul_right b ha;omega
  have cost:d*r≤e*(r-c):=by
    rw[Nat.mul_sub, Nat.mul_comm e c]
    have u:=congrArg (fun t=>r*t) de
    rw[mul_add,mul_comm r d,mul_comm r e] at u
    omega
  have id:r+a*(a-2+d)=(a-1)*e:=by
    rw[Nat.sub_mul,one_mul]
    have z0:=congrArg (fun t=>a*t) (show e=b+(a-2+d) by omega)
    rw[mul_add] at z0
    omega
  exact U2Bounds.lastFour ha wide hd (by omega) he large (pocket ee) id cost
    (fraction996 ep rp block)

def through57 : Prop := RootPortSecond198 (fun a b c =>
    Charge101.unmet Unified93.second a b c ∧ 5≤a ∧ 25000≤b ∧ deficit a b c-L a b≤57)

theorem close57 (pay:Pay1001) (x:Pay1005) (y:Pay1008) : through57 := by
  intro a b c st p _ _ _ _ _ _ _ _ _ _ _ _ _ _ hard
  obtain ⟨raw,ha,hb,small⟩:=p.1
  by_contra bad
  have h:=(gain1010 x y st raw hard (gain1002 pay st raw bad) bad).2 ha hb
  exact (not_lt_of_ge h.1) (Nat.lt_succ_of_le small)

def left1010 : Prop :=
  RootPortSecond198 (fun a b c =>
    (((thin (Charge101.unmet Unified93.second) a b c ∧ shortSecond a b c) ∧ tighter996 a b c) ∧
     sharp1002 a b c) ∧ sharp1010 a b c) ∧
  Box193 (beyond Unified109.finiteA) ∧ Box193 (beyond (Charge101.unmetBox Unified93.fb))

theorem equiv1010 (pay:Pay1001) (x:Pay1005) (y:Pay1008) : lastThree ↔ left1010 := by
  refine (equiv1002 pay).trans (and_congr ?_ Iff.rfl)
  constructor
  · intro g a b c st p
    exact g st ⟨p.1.1,p.2⟩
  intro g a b c st p lim edge t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 hh
  by_contra bad
  have h:=gain1010 x y st p.1.1.1.1.1.1 hh p.1.2 bad
  exact bad (g st ⟨⟨p.1,h⟩,p.2⟩ lim edge
    t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 hh)

#print axioms matchedGrid1010
#print axioms close57
#print axioms equiv1010
end RectangularH3.Reduction980
