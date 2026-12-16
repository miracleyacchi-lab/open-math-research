import Target
import Mathlib.Tactic.Linarith

/-! Exact rank budget for every long four-row format with an even
critical rank, including the upper endpoint handled separately by H3.
The inequalities are derived from the actual ceiling, without a modulus
restriction on the middle width or a finite exception list. -/
namespace RectangularH3.Four.Bins.Shape.Opposite
open scoped Nat

theorem rank_bounds (b c : ℕ) (hb : 4≤b) (hg : b+3≤c) (hu : c≤3*(b-1)) :
    2*b<expected 4 b c ∧ expected 4 b c≤b+c-2 ∧
    expected 4 b c≤3*b-2 ∧ c≤expected 4 b c := by
  have hw : c+3≤3*b := by omega
  have hd : 4+b+c-2=b+c+2 := by omega
  have hp : 0<b+c+2 := by omega
  unfold expected
  rw [hd]
  have ha : 4*b*c ≤ (b+c+2)*(b+c-2) := by
    let r := c-b
    have hr : 3≤r := by unfold r;omega
    have h : c=b+r := by unfold r;omega
    have hf : b+c-2+2=b+c := by omega
    rw [h] at hf ⊢
    nlinarith [Nat.mul_le_mul hr hr,congrArg ((b+(b+r)+2)*·) hf]
  have hb' : 4*b*c ≤ (b+c+2)*(3*b-2) := by
    have hf : 3*b-2+2=3*b := by omega
    nlinarith [Nat.mul_le_mul_left (b+2) hw,congrArg ((b+c+2)*·) hf]
  have hz : 4*b*c ≤ (b+c+2)*((4*b*c) ⌈/⌉ (b+c+2)) :=
    (_root_.ceilDiv_le_iff_le_mul hp).mp le_rfl
  refine ⟨?_,(_root_.ceilDiv_le_iff_le_mul hp).mpr ha,(_root_.ceilDiv_le_iff_le_mul hp).mpr hb',?_⟩
  · by_contra! h
    have ht := (_root_.ceilDiv_le_iff_le_mul hp).mp h
    nlinarith [Nat.mul_le_mul_left b hg]
  · by_contra! h
    have hs := Nat.mul_lt_mul_of_pos_left h hp
    nlinarith [Nat.mul_le_mul_right c hw]

theorem exact_budget (b c m : ℕ) (hb : 4≤b) (hg : b+3≤c)
    (hu : c≤3*(b-1)) (he : expected 4 b c=2*m) :
    ∃ D k l : ℕ, 0<l ∧ l≤m ∧ b=k+D ∧ m=b+D ∧ 0<D ∧
      c=m+l ∧ m<k*l ∧ k*l≤(D+2)*m := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := rank_bounds b c hb hg hu
  let D := m-b
  let k := b-D
  let l := c-m
  have hd : 0<D := by unfold D;omega
  have hk : D+2≤k := by unfold k D;omega
  have hl : D+2≤l := by unfold l D;omega
  have hM : m=b+D := by unfold D;omega
  have hB : b=k+D := by unfold k;omega
  have hC : c=m+l := by unfold l;omega
  have hq : 4*b*c≤(b+c+2)*(2*m) := by
    rw [←he]
    unfold expected
    rw [show 4+b+c-2=b+c+2 by omega]
    exact (_root_.ceilDiv_le_iff_le_mul (by omega : 0<b+c+2)).mp le_rfl
  refine ⟨D,k,l,by omega,by omega,hB,hM,hd,hC,?_,?_⟩
  · nlinarith [Nat.mul_le_mul_left k hl,Nat.mul_le_mul_right D hk]
  · rw [hC,hM,hB] at hq
    rw [hM,hB]
    nlinarith

#print axioms rank_bounds
#print axioms exact_budget
end RectangularH3.Four.Bins.Shape.Opposite
