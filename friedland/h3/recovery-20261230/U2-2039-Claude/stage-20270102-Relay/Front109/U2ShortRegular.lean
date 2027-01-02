import U2ShortDirect
namespace RectangularH3.U2Jan.Short73
open Boundary CentralPlan CentralCycle CentralColumns CentralRate CentralRounding CentralBalance CentralDirect CentralTransfer Distribution
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 42000
variable {a b t m D i j l : ℕ} {T : Table}

theorem regular (lo : 5≤a) (up : a≤8) (hb : 2001≤b) (ht : 5≤t)
    (st : t<610) (sq : 14*b≤t*t) (small : 2*mass a b t-b<260) :
    GridSpan a b (a+b-2+t) (expected a b (a+b-2+t)) := by
  let L := a+b-2
  let c := L+t
  let r := (a*b*c+(2*L+t-1))/(2*L+t)
  let m := r/a
  let D := 2*m-b
  let s := r*(L+c)-a*b*c
  have hl : L+2=a+b := by unfold L;omega
  have cc : c=L+t := rfl
  have rt : t≤b := by omega
  have rr : r=(a*b*c+(L+c-1))/(L+c) := by
    rw [show L+c=2*L+t by omega]
  obtain ⟨deficit,bd,ss⟩ := CentralRounding.rounded lo hb hl rr rfl (show s=_ from rfl)
  obtain ⟨pos,_,_,dt⟩ := removeFloors lo hb hl up ht rt rfl (show m=_ from rfl)
  have dl : b+D=2*m := by unfold D;omega
  have hh : Params a b c t r s m D :=
    ⟨lo,up,hb,rfl,dl,by omega,rt,dt,ss,by omega,deficit,by unfold L at *;omega⟩
  have h : Raw (instanceTable a b t) a b t m D := raw hh
  obtain ⟨hm,hd,cap,ell,sep⟩ := short_bounds lo up hb ht st sq small
  change 1000≤m at hm
  change 70≤D at hd
  change 100*(D+2)≤26*m at cap
  change 100*(t-D+6)≤40*m at ell
  change 2*D+7≤t at sep
  have w : Wide (instanceTable a b t) a m D := by
    refine ⟨h.toShape,hm,hd,cap,?_,?_⟩
    · exact fun i hi => CentralWidth.low hm pos (by omega : 100*t≤43*b) (h.width i hi)
    intro i hi
    obtain ⟨k,_,lb,lt,n,n',sigma⟩ := h.bounds i hi
    have low := Nat.mul_le_mul_right m (show 3≤a-2 by omega)
    have high := Nat.mul_le_mul_right (m+1) (show a-2≤6 by omega)
    omega
  have core : 5≤a ∧ a≤8 ∧ m+1≤b ∧ b≤2*m ∧ 2*m+2≤a+b-2+t := by omega
  exact Exact73.grid_all (z:=D*(m/2)) ⟨core,(by change 3*(D+2)+2≤m;omega),
    h.toShape,reduced48 w,direct48 w⟩


theorem from_short {c : ℕ} (h : CertificateScope.short a b c)
    (hb : 2001≤b) (sq : 14*b≤(c-(a+b-2))*(c-(a+b-2))) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨lo,up,_,_,ht,_,alt,_⟩ := h
  let t := c-(a+b-2)
  change 5≤t at ht
  obtain ⟨st,small⟩ := alt.resolve_left (by omega)
  have e : c=a+b-2+t := by unfold t at *;omega
  have eq : CertificateScope.rank a b c = LowLayout.rank0 a b t := by
    rw [e]
    unfold CertificateScope.rank LowLayout.rank0
    rw [show a+b-2+(a+b-2+t)=2*(a+b-2)+t by omega]
  rw [eq] at small
  rw [e]
  exact regular lo up hb ht st sq small

#print axioms regular
#print axioms from_short
end RectangularH3.U2Jan.Short73
