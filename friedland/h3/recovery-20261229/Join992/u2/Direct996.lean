import Inputs993
import Limits995
namespace RectangularH3.Reduction980
open Backwards107 Backwards107.YearEnd Upper.Ridge
set_option Elab.async false
set_option maxHeartbeats 17000000
set_option maxRecDepth 100000
variable {a b c d e r h : ℕ}

theorem fraction996 (ep:0<e) (rp:0<r)
    (miss:¬Gale.U2NativeWidthTest1225 b d e h r)
    (p q:ℕ) (q0:0<q) (cap:p≤b) (one:p*d≤q*e) (two:q*r≤p*h) : False := by
  have pp : 0<p:=by
    have := Nat.mul_pos q0 rp
    by_contra! t
    rw[show p=0 by omega,zero_mul] at two
    omega
  have ce : p*d ⌈/⌉ e ≤ q := by
    rw[Nat.ceilDiv_eq_add_pred_div]
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul ep).mpr
    rw[Nat.succ_mul];omega
  exact miss ⟨⟨p,by omega⟩,pp,(Nat.mul_le_mul_right r ce).trans two⟩

def detail996 (a b c:ℕ) : Prop :=
  let e:=deficit a b c
  let d:=e-L a b
  let s:=e%d
  2*a≤d+2 ∧ (d+7≤3*a → 2*s+2≤d) ∧ a-2≤s ∧
   Nat.gcd d e=1 ∧ s=e%d ∧ (2*a=d+2 → 2*e≤a*(a-2+d)*d)

def tighter996 (a b c:ℕ) : Prop :=
  let e:=deficit a b c
  let d:=e-L a b
  5≤a → 25000≤b → 34≤d ∧ b<Rim994.roof d ∧
   (10*d≤b → d*d≤e → detail996 a b c)

theorem needed996 (st:Strict a b c) (p : Charge101.unmet Unified93.second a b c)
    (hh: CurrentP71.hard a b c (expected a b c)) : tighter996 a b c := by
  let e:=deficit a b c
  let d:=e-L a b
  let r:=expected a b c
  let s:=e%d
  let m:=e/d
  have w : Checked49.two a b c := p.1.1.1.1.1
  have tight : Checked48.tightSecond a b c := w.1.1
  have border : ¬U2Sector40.borderCovered49 a b c := w.1.2
  have z : Checked47.left2 a b c := tight.1.1
  have old : Checked42.second a b c := z.1.1
  have dedicated : ¬U2Sector40.dedicatedCovered47 a b c := z.2.2
  have basic : U2Sector40.residual40 a b c := old.1.1.1.2
  have rim : ¬U2Sector40.covered42 a b c := fun h => old.1.2 (.inl h)
  intro ha hb
  have hd : 32≤d:=by
    by_contra! l
    have := (shortSecond_of_raw p ha).2.1 (by change d≤31;omega)
    omega
  have ab : 4*a≤b:=by have := basic.2.2.1;omega
  have de : L a b+d=e := by unfold d;omega
  have he : e+2=a+b+d := by unfold L at de;omega
  have ep : 0<e:=by omega
  have large : e<a*(a-2+d)*d := by
    by_contra! f
    exact rim ⟨ha,show 2≤d by omega,.inl f⟩
  have main (dd:10*d≤b) (ee:d*d≤e) : detail996 a b c := by
    obtain ⟨_,lo,hi,_⟩:=(shortSecond_of_raw p ha).2.2 ab (by omega) dd ee
    change a-2≤s at lo
    change s+(a-2)≤d at hi
    have dp:0<d:=by omega
    have by2:e≤2*b:=by omega
    have rem:s≤(a-3)*m:=by
      have dm:= (Nat.le_div_iff_mul_le dp).mpr ee
      have u:=Nat.mul_le_mul_right m (show 1≤a-3 by omega)
      change d≤m at dm;omega
    have g:Nat.gcd d e=1:=by
      have g0:=Nat.gcd_pos_of_pos_left e dp
      by_contra! n
      exact rim ⟨ha,show 2≤d by omega,.inr ⟨by2,rem,.inl (show 2≤Nat.gcd d e by omega)⟩⟩
    obtain ⟨cap,small⟩:=Rim994.lower (m:=m) (s:=s) ha hd ab dd he rfl rfl ee g lo hi
      (fun i j k l=> dedicated ⟨ha,i,j,k,l⟩)
      (fun i j k l=> border ⟨ha,i,j,k,l⟩)
    refine ⟨cap,small,lo,g,rfl,?_⟩
    intro ad
    change 2*a=d+2 at ad
    have remEq:e%d=a-2:=by
      have u:=small (by omega)
      change s=a-2; omega
    have miss : ¬Gale.U2NativeWidthTest1225 b d e (r-c) r:=fun h =>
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
      have z:=congrArg (fun t=>a*t) (show e=b+(a-2+d) by omega)
      rw[mul_add] at z
      omega
    exact Rim994.upper ha ad remEq g cost id large (fun h=>hh (.inl h))
      (fraction996 ep rp miss) by2
  obtain ⟨minD,width⟩:=Rim994.limits (s:=s) ab hd hb he large main
  exact ⟨minD,width,main⟩

theorem u2Strip996 : RootPortSecond198 (fun a b c =>
    Charge101.unmet Unified93.second a b c ∧ ¬tighter996 a b c) := by
  intro a b c st p _ _ _ _ _ _ _ _ _ _ _ _ _ _ hard
  exact (p.1.2 (needed996 st p.1.1 hard)).elim

theorem u2Through33 : RootPortSecond198 (fun a b c =>
    Charge101.unmet Unified93.second a b c ∧ 5≤a ∧ 25000≤b ∧ deficit a b c-L a b≤33) := by
  intro a b c st p _ _ _ _ _ _ _ _ _ _ _ _ _ _ hard
  obtain ⟨raw,ha,hb,small⟩:=p.1
  have hi:=(needed996 st raw hard ha hb).1
  omega

def left996 : Prop :=
  RootPortSecond198 (fun a b c => (thin (Charge101.unmet Unified93.second) a b c ∧ shortSecond a b c) ∧
    tighter996 a b c) ∧
  Box193 (beyond Unified109.finiteA) ∧ Box193 (beyond (Charge101.unmetBox Unified93.fb))

theorem trim996 : lastThree ↔ left996 := by
  refine and_congr ?_ Iff.rfl
  constructor
  · intro g a b c st p
    exact g st ⟨p.1.1,p.2⟩
  intro g a b c st p lim edge t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 hh
  exact g st ⟨⟨p.1,needed996 st p.1.1.1.1 hh⟩,p.2⟩ lim edge
    t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 hh

#print axioms needed996
#print axioms u2Strip996
#print axioms u2Through33
#print axioms trim996
end RectangularH3.Reduction980
