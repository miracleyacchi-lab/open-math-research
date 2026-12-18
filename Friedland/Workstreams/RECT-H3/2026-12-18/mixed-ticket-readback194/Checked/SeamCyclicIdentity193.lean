import SeamSawtooth193
import Mathlib.Tactic.LinearCombination

/-! Algebraic readback of SEVEN (1) at the critical-rank values.
No Mark/Tangent geometry is claimed in this file. -/
namespace RectangularH3.SmallWide
open scoped BigOperators

def seamMechanical193 {a : ℕ} (h i : ZMod a) : ℕ :=
  ((h*i).val+h.val)/a

theorem seamMechanical_bit193 {a : ℕ} [NeZero a] (h i : ZMod a) :
    seamMechanical193 h i ≤ 1 := by
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne a))).mpr
  have h₁ := ZMod.val_lt (h*i)
  have h₂ := ZMod.val_lt h
  omega

noncomputable def seamOmega193 {a : ℕ} (h i : ZMod a) : ℝ :=
  -((h*(i+1)).val:ℝ)/(a:ℝ)

theorem seamMechanical_diff193 {a : ℕ} [NeZero a] (h i : ZMod a) :
    seamOmega193 h i - seamOmega193 h (i-1) =
      (seamMechanical193 h i:ℝ)-(h.val:ℝ)/(a:ℝ) := by
  have he : i-1+1=i := by ring
  have hval : (h*(i+1)).val = ((h*i).val+h.val)%a := by
    rw [mul_add,mul_one,ZMod.val_add]
  have hrec : (h*(i+1)).val + a*seamMechanical193 h i = (h*i).val+h.val := by
    rw [hval,seamMechanical193]
    exact Nat.mod_add_div _ _
  have hr : ((h*(i+1)).val:ℝ)+(a:ℝ)*(seamMechanical193 h i:ℝ) =
      ((h*i).val:ℝ)+(h.val:ℝ) := by exact_mod_cast hrec
  unfold seamOmega193
  rw [he]
  have ha : (a:ℝ)≠0 := by exact_mod_cast NeZero.ne a
  field_simp [ha]
  linarith only [hr]

/-- The owner/receiver increments after substituting the actual
normalizations R=a(m+H), σ/a=(m+H)(2L+t)-b(L+t).
Squares disappear exactly because the summands are mechanical bits. -/
theorem seam_actual_scalar_step193
    (a m D t H u₀ u₁ u₂ S₂ S₃ : ℝ)
    (h₀ : u₀=0 ∨ u₀=1) (h₂ : u₂=0 ∨ u₂=1) :
    let b := 2*m-D
    let y := t-2*D
    let L := a+b-2
    let R := a*(m+H)
    let σavg := (m+H)*(2*L+t)-b*(L+t)
    (m+u₀)*(D+u₀+u₁) -
      ((b-m-u₂)*(D+y+a-2-u₁-u₂)-(R-2*m-u₁-u₂)+σavg+S₂-S₃) =
    (m+D)*(u₀-H)+(2*m-D-1)*(u₁-H)+(m+y+a-3)*(u₂-H)
      + (u₀+u₀*u₁-u₂-u₁*u₂)+(S₃-S₂) := by
  dsimp only
  have h0 : u₀^2-u₀=0 := by rcases h₀ with rfl|rfl <;> norm_num
  have h2 : u₂^2-u₂=0 := by rcases h₂ with rfl|rfl <;> norm_num
  linear_combination h0 - h2

/-- A cyclic sequence with zero discrete derivative is constant.
The natural-cast representative supplies the induction index, so no
extra orbit/transitivity premise is used. -/
theorem seam_cyclic_constant193 {a : ℕ} [NeZero a] (F : ZMod a → ℝ)
    (h : ∀ i, F i=F (i-1)) : ∀ i, F i=F 0 := by
  have hNat (k : ℕ) : F (k:ZMod a)=F 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := h ((k+1:ℕ):ZMod a)
      rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hstep
      simpa only [Nat.cast_succ] using hstep.trans ih
  intro i
  simpa only [ZMod.natCast_zmod_val] using hNat i.val

/-- The original transport increments imply the closed sawtooth readback.
The hypothesis is the paper's recursion using actual supplies and
demands, not the mean inequality or the closed formula. -/
theorem seam_seven_readback193 {a : ℕ} [NeZero a]
    (h σ : ZMod a) (C : ZMod a → ℕ) (m D t : ℝ)
    (hrec : let u := seamMechanical193 h
      let b := 2*m-D
      let y := t-2*D
      let L := (a:ℝ)+b-2
      let H := (h.val:ℝ)/(a:ℝ)
      let R := (a:ℝ)*(m+H)
      let σavg := (m+H)*(2*L+t)-b*(L+t)
      ∀ i : ZMod a, (C i:ℝ)-(C (i-1):ℝ) =
        (m+(u i:ℝ))*(D+(u i:ℝ)+u (i+1)) -
        ((b-m-u (i+2))*(D+y+a-2-u (i+1)-u (i+2))-
        (R-2*m-u (i+1)-u (i+2))+σavg+
        ((σ*(i+2)).val:ℝ)/(a:ℝ)-((σ*(i+3)).val:ℝ)/(a:ℝ))) :
    let y := t-2*D
    let u := seamMechanical193 h
    ∀ i j : ZMod a, (C i:ℝ)-(C j:ℝ) =
      (m+D)*((((h*(j+1)).val:ℝ)-((h*(i+1)).val:ℝ))/(a:ℝ))+
      (2*m-D-1)*((((h*(j+2)).val:ℝ)-((h*(i+2)).val:ℝ))/(a:ℝ))+
      (m+y+(a:ℝ)-3)*((((h*(j+3)).val:ℝ)-((h*(i+3)).val:ℝ))/(a:ℝ))+
      (seamBinarySlack193 u σ i-seamBinarySlack193 u σ j) := by
  let u := seamMechanical193 h
  let H := (h.val:ℝ)/(a:ℝ)
  let y := t-2*D
  let F (i : ZMod a) :=
    (m+D)*seamOmega193 h i+(2*m-D-1)*seamOmega193 h (i+1)+
      (m+y+(a:ℝ)-3)*seamOmega193 h (i+2)+seamBinarySlack193 u σ i
  have hbit (i : ZMod a) : (u i:ℝ)=0 ∨ (u i:ℝ)=1 := by
    have hB : u i≤1 := seamMechanical_bit193 h i
    have hz : u i=0 ∨ u i=1 := by omega
    rcases hz with hz|hz <;> simp [hz]
  have hDiff (i : ZMod a) : (C i:ℝ)-F i = (C (i-1):ℝ)-F (i-1) := by
    have H1 : i-1+1=i := by ring
    have H2 : i-1+2=i+1 := by ring
    have H3 : i-1+3=i+2 := by ring
    have E1 : i+1-1=i := by ring
    have E2 : i+2-1=i+1 := by ring
    have D0 := seamMechanical_diff193 h i
    have D1 := seamMechanical_diff193 h (i+1)
    have D2 := seamMechanical_diff193 h (i+2)
    rw [E1] at D1
    rw [E2] at D2
    have Hscalar := seam_actual_scalar_step193 (a:ℝ) m D t H
      (u i) (u (i+1)) (u (i+2)) (((σ*(i+2)).val:ℝ)/(a:ℝ))
      (((σ*(i+3)).val:ℝ)/(a:ℝ)) (hbit i) (hbit (i+2))
    have hstep := (hrec i).trans Hscalar
    have hΩ0 : seamOmega193 h i-seamOmega193 h (i-1)=(u i:ℝ)-H := D0
    have hΩ1 : seamOmega193 h (i+1)-seamOmega193 h i=(u (i+1):ℝ)-H := D1
    have hΩ2 : seamOmega193 h (i+2)-seamOmega193 h (i+1)=(u (i+2):ℝ)-H := D2
    have EF : F i-F (i-1) =
          (m+D)*((u i:ℝ)-H)+(2*m-D-1)*((u (i+1):ℝ)-H)+
          (m+y+(a:ℝ)-3)*((u (i+2):ℝ)-H)+
          ((u i:ℝ)+(u i:ℝ)*(u (i+1):ℝ)-(u (i+2):ℝ)-(u (i+1):ℝ)*(u (i+2):ℝ))+
          (((σ*(i+3)).val:ℝ)/(a:ℝ)-((σ*(i+2)).val:ℝ)/(a:ℝ)) := by
      dsimp only [F,seamBinarySlack193]
      rw [H1,H2,H3]
      linear_combination (m+D)*hΩ0+(2*m-D-1)*hΩ1+(m+y+(a:ℝ)-3)*hΩ2
    dsimp only [y] at EF
    linarith only [hstep,EF]
  have hConst := seam_cyclic_constant193 (fun i => (C i:ℝ)-F i) hDiff
  dsimp only
  intro i j
  have hC : (C i:ℝ)-(C j:ℝ) = F i-F j := by
    linarith only [(hConst i).trans (hConst j).symm]
  rw [hC]
  dsimp [F,seamOmega193]
  have a1 (k : ZMod a) : k+1+1=k+2 := by ring
  have a2 (k : ZMod a) : k+2+1=k+3 := by ring
  simp only [a1,a2]
  ring

#print axioms seamMechanical_diff193
#print axioms seam_actual_scalar_step193
#print axioms seam_cyclic_constant193
end RectangularH3.SmallWide
