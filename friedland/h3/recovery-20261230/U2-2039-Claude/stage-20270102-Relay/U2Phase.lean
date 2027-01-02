import U2Cross
namespace RectangularH3.U2Jan.CentralDirect
open CentralPlan CentralColumns CentralBalance CentralCycle CentralTransfer CentralRate
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 34000
variable {a b t : ℕ}
theorem actualShift {δ : ℕ} (smallδ : δ ≤ 2*mass a b t-b+2) (lo : 5≤a) (up : a≤8) (hb : 2001≤b) (ht : 5≤t)
    (upper : t+6≤a+b-2) (active : 19226≤b → b<4*t+540)
    (frac : 100*t≤43*b)
    (outside : ¬ (b≤19225 ∧ t<610 ∧ 2*mass a b t-b<260)) :
    let T := instanceTable a b t
    let m := mass a b t
    let D := 2*m-b
    Shape T a m D ∧ Checks73 T a m D (D*(m/2)+δ) ∧ Direct T a (D*(m/2)+δ) := by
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
  have win : (b ≤ 19225 ∧ t < 610 ∧ D < 260) ∨ (260 ≤ D ∧ 2*D+7 ≤ t) :=
    window lo up hb ht rt active
  have ge : 260 ≤ D ∧ 2*D+7 ≤ t := win.resolve_left outside
  have bounds : 1000 ≤ m ∧ 1000*(D+2) ≤ 304*m ∧ 69*m ≤ 100*(b-m-1) ∧
      100*(t-D+6) ≤ 45*m := smallSide lo up hb ht frac
  obtain ⟨hm,cap,bK,bl⟩ := bounds
  have small : Low (instanceTable a b t) a m D := by
    refine ⟨h.toShape,⟨hm,ge.1,cap⟩,?_,?_⟩
    · exact fun i hi => CentralWidth.low hm pos frac (h.width i hi)
    intro i hi
    obtain ⟨k,_,ll,lh,n,_,q⟩ := h.bounds i hi
    have u := Nat.mul_le_mul_right m (show 3 ≤ a-2 by omega)
    omega

  let T := instanceTable a b t
  let S := { T with C := fun i=>T.C i+δ }
  have shape : Shape S a m D := by
    refine ⟨small.order,small.source,small.prev,?_⟩
    intro i hi
    have eq := small.balance i hi
    change T.N i+T.M i*T.d i+(T.C (T.prev i)+δ)=T.K i*T.l i+T.sigma i+(T.C i+δ)
    rw [←Nat.add_assoc,←Nat.add_assoc]
    exact congrArg (fun v=>v+δ) eq
  have newLow : Low S a m D := by
    refine ⟨shape,small.width,?_,small.size⟩
    intro i hi
    have width : 8*T.C i≤7*(2*b+t+4)+32 := h.width i hi
    change δ≤D+2 at smallδ
    change T.C i+δ≤5*m
    omega
  have upperN : ∀i,i<a → S.N i≤6*(m+1) := by
    intro i hi
    exact Nat.le_trans (h.bounds i hi).2.2.2.2.2.1
      (Nat.mul_le_mul_right (m+1) (show a-2≤6 by omega))
  have adj (i) : T.C i+δ+D*(m/2)=T.C i+(D*(m/2)+δ) := by omega
  refine ⟨small.toShape,?_,?_⟩
  · change Checks73 T a m D (D*(m/2)+δ)
    have aux := lowPlan newLow
    simp only [Checks73,p,q,e,CentralPlan.r,S,adj] at aux ⊢
    exact aux
  change Direct T a (D*(m/2)+δ)
  have aux := direct newLow upperN
  simp only [Direct,basic,other,askA,askB,p,q,e,CentralPlan.r,S,adj] at aux ⊢
  exact aux

#print axioms actualShift
end RectangularH3.U2Jan.CentralDirect
