import U2ShiftRealization
namespace RectangularH3.U2Jan.Shifted
open Boundary CentralPlan CentralCycle CentralRounding CentralRate Compact Relay.Plan
open LowLayout (rank0 shift)
noncomputable section
set_option maxHeartbeats 9500000
set_option maxRecDepth 35000
set_option Elab.async false
variable {a b t δ ρ r0 : ℕ}
local notation "T0" => instanceTable a b t
local notation "R0" => rank0 a b t
local notation "D0" => 2*mass a b t-b

theorem phaseRem (dv : a ∣ ρ*r0) (n : ℕ) : rem a r0 n=rem a r0 (n%ρ) := by
  obtain ⟨m,e⟩ := dv
  unfold rem
  conv_lhs => rw [←Nat.mod_add_div n ρ,Nat.add_mul,
    Nat.mul_right_comm ρ (n/ρ) r0,e,Nat.mul_assoc a,Nat.add_mul_mod_self_left]

theorem phase (pos : 0<a) (dv : a ∣ ρ*r0) {x y : ℕ} (con : x%ρ=y%ρ) (k : ℕ) :
    rem a r0 (x+k)=rem a r0 (y+k) ∧ M a r0 (x+k)=M a r0 (y+k) := by
  have r (l) : rem a r0 (x+l)=rem a r0 (y+l) := by
    rw [phaseRem dv (x+l),phaseRem dv (y+l),Nat.add_mod x,con,←Nat.add_mod]
  refine ⟨r _,?_⟩
  apply Nat.eq_of_mul_eq_mul_left pos
  have l := step a r0 (x+k)
  have q := step a r0 (y+k)
  rw [Nat.add_assoc x k 1,r (k+1),←Nat.add_assoc y k 1,r k] at l
  omega

theorem period (pos : 0<a) (dv : a ∣ ρ*R0) {i j : ℕ} (con : i%ρ=j%ρ) :
    (T0).M i=(T0).M j ∧ (T0).d i=(T0).d j ∧ (T0).C i=(T0).C j := by
  let σ := R0*(a+b-2+(a+b-2+t))-a*b*(a+b-2+t)
  have ds : a∣ρ*σ := by
    unfold σ
    rw [Nat.mul_sub,←Nat.mul_assoc]
    apply Nat.dvd_sub (dvd_mul_of_dvd_left dv _)
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _) _
  have p := phase pos dv con
  refine ⟨(p 0).2,?_,?_⟩
  · change nextD a b R0 i=nextD a b R0 j
    unfold nextD
    rw [show M a R0 i=M a R0 j from (p 0).2,(p 1).2]
  change valC a b t R0 σ (mass a b t) D0 i=valC a b t R0 σ (mass a b t) D0 j
  simp only [valC,bit,(p 1).1,(p 2).1,(p 3).1,(p 1).2,(p 2).2,(phase pos ds con 3).1]

theorem chooseShift (w : LowLayout.Active a b t) (dv : a ∣ ρ*R0) :
    ∃ δ, Allowed a b t δ ∧ ∀i : Fin a, i.val%ρ=0 → cutAt a b t δ i=(T0).d i.val-1 := by
  have ha : 0<a := by have := w.core.1;omega
  let d := (T0).d 0
  let C := (T0).C 0 + shift a b t
  let δ := d-1-C%d
  have lo : 2≤d := ((LowLayout.inputs w).2.1.2.2 0 ha).1
  have hi : d≤D0+2 := ((LowLayout.inputs w).1.source 0 ha).2.2.2
  refine ⟨δ,⟨w,by unfold δ;omega⟩,?_⟩
  intro i e
  have per := period ha dv (i:=i.val) (j:=0) (by simpa using e)
  have r : CentralPlan.r T0 (shift a b t+δ) i.val=d-1 := by
    have less : C%d<d := Nat.mod_lt _ (by omega)
    have id : C%d+δ=d-1 := by unfold δ;omega
    unfold CentralPlan.r
    rw [per.2.2,per.2.1,←Nat.add_assoc]
    change (C+δ)%d=d-1
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show δ<d by omega),id,Nat.mod_eq_of_lt (by omega)]
  unfold cutAt
  rw [r,per.2.1]
  split <;> rfl

#print axioms period
#print axioms chooseShift
end
end RectangularH3.U2Jan.Shifted
