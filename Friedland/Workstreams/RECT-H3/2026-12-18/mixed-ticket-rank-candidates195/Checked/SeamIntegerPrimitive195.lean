import SeamCriticalMixed193
import Mathlib.Tactic.LinearCombination

/-! Construct the signed integer cyclic transport, instead of assuming
that there is an integer array satisfying the SEVEN recurrence. -/
namespace RectangularH3.SmallWide
open scoped BigOperators

theorem cyclic_integer_primitive195 {a : ℕ} [NeZero a]
    (F : ZMod a → ℝ) (d : ZMod a → ℤ)
    (hd : ∀ i, (d i:ℝ)=F i-F (i-1)) :
    ∃ S : ZMod a → ℤ, ∀ i, (S i:ℝ)-(S (i-1):ℝ)=(d i:ℝ) := by
  let T (n : ℕ) := ∑ j ∈ Finset.range n, d (((j+1:ℕ):ZMod a))
  have hT (n : ℕ) : (T n:ℝ)=F (n:ZMod a)-F 0 := by
    induction n with
    | zero => simp [T]
    | succ n ih =>
      change ((∑ j ∈ Finset.range (n+1), d (((j+1:ℕ):ZMod a)) : ℤ):ℝ) = _
      rw [Finset.sum_range_succ,Int.cast_add]
      change (T n:ℝ)+(d (((n+1:ℕ):ZMod a)):ℝ) = _
      rw [ih,hd,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      ring
  let S (i : ZMod a) := T i.val
  have hS (i : ZMod a) : (S i:ℝ)=F i-F 0 := by
    simpa only [ZMod.natCast_zmod_val] using hT i.val
  exact ⟨S,fun i => by rw [hS,hS,hd]; ring⟩

/-- The real recurrence admits an explicit antiderivative on the cycle. -/
theorem seam_real_primitive195 {a : ℕ} [NeZero a]
    (h σ : ZMod a) (m D t : ℝ) :
    let u := seamMechanical193 h
    let b := 2*m-D
    let y := t-2*D
    let L := (a:ℝ)+b-2
    let H := (h.val:ℝ)/(a:ℝ)
    let R := a*(m+H)
    let σavg := (m+H)*(2*L+t)-b*(L+t)
    ∃ F : ZMod a → ℝ, ∀ i,
      F i-F (i-1) =
        (m+(u i:ℝ))*(D+(u i:ℝ)+u (i+1)) -
        ((b-m-u (i+2))*(D+y+a-2-u (i+1)-u (i+2))-
        (R-2*m-u (i+1)-u (i+2))+σavg+
        ((σ*(i+2)).val:ℝ)/(a:ℝ)-((σ*(i+3)).val:ℝ)/(a:ℝ)) := by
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
  refine ⟨F,fun i => ?_⟩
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
  have hΩ0 : seamOmega193 h i-seamOmega193 h (i-1)=(u i:ℝ)-H := D0
  have hΩ1 : seamOmega193 h (i+1)-seamOmega193 h i=(u (i+1):ℝ)-H := D1
  have hΩ2 : seamOmega193 h (i+2)-seamOmega193 h (i+1)=(u (i+2):ℝ)-H := D2
  dsimp only at Hscalar
  rw [Hscalar]
  dsimp only [F,seamBinarySlack193]
  rw [H1,H2,H3]
  dsimp only [y]
  linear_combination (m+D)*hΩ0+(2*m-D-1)*hΩ1+(m+(t-2*D)+(a:ℝ)-3)*hΩ2

theorem seam_slack_cast195 {a : ℕ} [NeZero a] (s : ℕ) (i : ZMod a) :
    let σ : ZMod a := s
    (s:ℝ)/(a:ℝ)+((σ*(i+2)).val:ℝ)/(a:ℝ)-((σ*(i+3)).val:ℝ)/(a:ℝ) =
      ((s/a + seamMechanical193 σ (i+2) : ℕ):ℝ) := by
  let σ : ZMod a := s
  have hs : σ.val=s%a := ZMod.val_natCast a s
  have hi : i+2+1=i+3 := by ring
  have hmod : (σ*(i+3)).val = ((σ*(i+2)).val+σ.val)%a := by
    rw [←hi,mul_add,mul_one,ZMod.val_add]
  have hsum : (σ*(i+3)).val+a*seamMechanical193 σ (i+2) =
      (σ*(i+2)).val+σ.val := by
    rw [hmod,seamMechanical193]
    exact Nat.mod_add_div _ _
  have hsumR : ((σ*(i+3)).val:ℝ)+(a:ℝ)*(seamMechanical193 σ (i+2):ℝ) =
      ((σ*(i+2)).val:ℝ)+(σ.val:ℝ) := by exact_mod_cast hsum
  have hqR : ((σ.val:ℕ):ℝ)+(a:ℝ)*(s/a:ℕ)=(s:ℝ) := by
    rw [hs]
    exact_mod_cast Nat.mod_add_div s a
  have ha : (a:ℝ)≠0 := by exact_mod_cast NeZero.ne a
  change (s:ℝ)/(a:ℝ)+((σ*(i+2)).val:ℝ)/(a:ℝ)-((σ*(i+3)).val:ℝ)/(a:ℝ)=_
  push_cast
  field_simp [ha]
  linarith only [hsumR,hqR]

#print axioms cyclic_integer_primitive195
#print axioms seam_real_primitive195
#print axioms seam_slack_cast195
end RectangularH3.SmallWide
