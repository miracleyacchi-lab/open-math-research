import Direct996
import Cap1002
import Edge1002
namespace RectangularH3.Reduction980
open Backwards107 Backwards107.YearEnd Upper.Ridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 110000

def Pay1001 : Prop := ∀ {a b c d k t z:ℕ}, Strict a b c → 5≤a →
    deficit a b c=L a b+d →
    2≤t → d=deficit a b c%d+t → deficit a b c%d=k*t+(z+1) →
    d<b-a+2 → deficit a b c%d<deficit a b c/d →
    k+(t+z)≤deficit a b c/d → k=0 →
    deficit a b c≤(deficit a b c/d+1-(t+z))*(d+(a-3)) →
    (k+2)*(deficit a b c/d)+k+1≤b → GridSpan a b c (expected a b c)

def sharp1002 (a b c:ℕ) : Prop :=
  let e:=deficit a b c
  let d:=e-L a b
  5≤a → 100≤b → 16≤d → (4*a≤b ∨ 3500≤b) →
    (d*d≤e → (e/d+2-d)*(d+(a-3))<e) ∧
    (∀v:ℕ, 3≤v → b<U2Bounds.cap1002 d v) ∧
    (25000≤b → 54≤d)

theorem gain1002 (pay:Pay1001) {a b c:ℕ} (st:Strict a b c)
    (p:Charge101.unmet Unified93.second a b c)
    (no:¬GridSpan a b c (expected a b c)) : sharp1002 a b c := by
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
  intro ha hb hd sector
  change 16≤d at hd
  have ab : 4*a≤b:=by
    have h:=basic.2.2.2.1
    change b<3500 ∨ 4*a<b ∨ d<16 at h
    omega
  have de:L a b+d=e:=by unfold d;omega
  have he:e+2=a+b+d:=by unfold L at de;omega
  have large:e<a*(a-2+d)*d:=by
    by_contra! f
    exact rim ⟨ha,show 2≤d by omega,.inl f⟩
  have miss (ee:d*d≤e):(e/d+2-d)*(d+(a-3))<e:=by
    by_contra! price
    have dp:0<d:=by omega
    have dd:10*d≤b:=by
      have h:=Nat.mul_le_mul_right d hd
      omega
    obtain ⟨_,lo,hi,_⟩:=(shortSecond_of_raw p ha).2.2 ab hb dd ee
    change a-2≤s at lo
    change s+(a-2)≤d at hi
    have dm:d≤m:=(Nat.le_div_iff_mul_le dp).mpr ee
    have limit:16*m≤e:=(Nat.mul_le_mul_right m hd).trans (Nat.mul_div_le e d)
    apply no
    refine pay (d:=d) (k:=0) (t:=d-s) (z:=s-1) st ha de.symm
      (by omega) ?_ ?_ (by omega) ?_ ?_ rfl ?_ ?_
    · change d=s+(d-s);omega
    · change s=0*(d-s)+(s-1+1);omega
    · change s<m;omega
    · change 0+(d-s+(s-1))≤m;omega
    · change e≤(m+1-(d-s+(s-1)))*(d+(a-3))
      rw [show m+1-(d-s+(s-1))=m+2-d by omega]
      exact price
    · change (0+2)*m+0+1≤b;omega
  have cap:=fun (v:ℕ) (hv:3≤v)=>U2Bounds.envelope ha hd he large miss hv
  refine ⟨miss,cap,?_⟩
  intro wide
  have h52:=U2Bounds.low hd wide cap
  change 54≤d
  by_contra! short
  have ee:d*d≤e:=by
    have q:=Nat.mul_le_mul (show d≤53 by omega) (show d≤53 by omega)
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
  exact U2Bounds.lastTwo ha wide h52 (by omega) he large
    (U2Bounds.saving hd ee (miss ee)) id cost (fraction996 ep rp block)

def through53 : Prop := RootPortSecond198 (fun a b c =>
    Charge101.unmet Unified93.second a b c ∧ 5≤a ∧ 25000≤b ∧ deficit a b c-L a b≤53)

theorem close53 (pay:Pay1001) : through53 := by
  intro a b c st p _ _ _ _ _ _ _ _ _ _ _ _ _ _ hard
  obtain ⟨raw,ha,hb,small⟩:=p.1
  by_contra bad
  have h:=(needed996 st raw hard ha hb).1
  have k:=(gain1002 pay st raw bad ha (by omega) (by omega) (.inr (by omega))).2.2 hb
  omega

def movedSector : Prop := RootPortSecond198 (fun a b c =>
    Charge101.unmet Unified93.second a b c ∧ ¬sharp1002 a b c)

theorem closeMoved (pay:Pay1001) : movedSector := by
  intro a b c st p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  by_contra bad
  exact p.1.2 (gain1002 pay st p.1.1 bad)

def left1002 : Prop :=
  RootPortSecond198 (fun a b c =>
    ((thin (Charge101.unmet Unified93.second) a b c ∧ shortSecond a b c) ∧ tighter996 a b c) ∧
    sharp1002 a b c) ∧
  Box193 (beyond Unified109.finiteA) ∧ Box193 (beyond (Charge101.unmetBox Unified93.fb))

theorem equiv1002 (pay:Pay1001) : lastThree ↔ left1002 := by
  refine trim996.trans (and_congr ?_ Iff.rfl)
  constructor
  · intro g a b c st p
    exact g st ⟨p.1.1,p.2⟩
  intro g a b c st p lim edge t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 hh
  by_contra bad
  have h:=gain1002 pay st p.1.1.1.1.1 bad
  exact bad (g st ⟨⟨p.1,h⟩,p.2⟩ lim edge
    t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 hh)

def both34 : Prop := GridSpan 16 26045 390118 390627 ∧ GridSpan 17 28254 451472 452015

theorem close34 (pay:Pay1001) : both34 := by
  constructor
  · have st:Strict 16 26045 390118:=by constructor <;> decide +kernel
    have g:=pay (d:=34) (k:=0) (t:=19) (z:=14) st (by decide) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
      (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    exact g
  · have st:Strict 17 28254 451472:=by constructor <;> decide +kernel
    have g:=pay (d:=34) (k:=0) (t:=19) (z:=14) st (by decide) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
      (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    exact g
#print axioms close34
#print axioms close53
#print axioms closeMoved
#print axioms equiv1002
end RectangularH3.Reduction980
