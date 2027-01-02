import U2Direct48
namespace RectangularH3.U2Jan.Wider
open Boundary CentralPlan CentralCycle CentralColumns CentralRate CentralRounding CentralBalance CentralDirect CentralTransfer Distribution
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 42000
variable {a b t m D i j l : ℕ} {T : Table}

theorem above43 (lo : 5≤a) (up : a≤8) (hb : 2001≤b)
    (left : 43*b<100*t) (right : 100*t≤48*b ∨ 2*t+92≤b) :
    GridSpan a b (a+b-2+t) (expected a b (a+b-2+t)) := by
  have ht : 5≤t := by omega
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
  obtain ⟨hm,hd,cap,ell,w1,w2,sep⟩ := near_half lo up hb ht left right
  change 1175≤m at hm
  change 350≤D at hd
  change 3*(D+2)+2≤m at cap
  change 2*(t-D+6+13)≤m at ell
  change 175*b≤1000*D at w1
  change 100*t≤303*D at w2
  change 2*D+7≤t at sep
  have w : Wide (instanceTable a b t) a m D := by
    refine ⟨h.toShape,hm,hd,by omega,cap,?_,?_⟩
    · exact fun i hi => CentralWidth.high hd w1 w2 (h.width i hi)
    intro i hi
    obtain ⟨k,_,lb,lt,n,n',sigma⟩ := h.bounds i hi
    have low := Nat.mul_le_mul_right m (show 3≤a-2 by omega)
    have high := Nat.mul_le_mul_right (m+1) (show a-2≤6 by omega)
    omega
  have core : 5≤a ∧ a≤8 ∧ m+1≤b ∧ b≤2*m ∧ 2*m+2≤a+b-2+t := by omega
  exact Exact73.grid_all (z:=D*(m/2)) ⟨core,(by change 3*(D+2)+2≤m;omega),
    h.toShape,reduced48 w,direct48 w⟩

theorem up_to48 (co : Core a b t) (right : 100*t≤48*b) :
    GridSpan a b (a+b-2+t) (expected a b (a+b-2+t)) := by
  by_cases h : 100*t≤43*b
  · exact Latest.low co h
  exact above43 co.1 co.2.1 co.2.2.1 (by omega) (.inl right)

theorem edge48 : GridSpan 7 20000 29605 (expected 7 20000 29605) :=
  above43 (a:=7) (b:=20000) (t:=9600) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem near (co : Core a b t) (right : 2*t+92≤b) :
    GridSpan a b (a+b-2+t) (expected a b (a+b-2+t)) := by
  by_cases h : 100*t≤43*b
  · exact Latest.low co h
  exact above43 co.1 co.2.1 co.2.2.1 (by omega) (.inr right)

theorem half_example : GridSpan 7 20000 29959 (expected 7 20000 29959) :=
  above43 (a:=7) (b:=20000) (t:=9954) (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms near
#print axioms half_example
#print axioms above43
#print axioms up_to48
#print axioms edge48
end RectangularH3.U2Jan.Wider
