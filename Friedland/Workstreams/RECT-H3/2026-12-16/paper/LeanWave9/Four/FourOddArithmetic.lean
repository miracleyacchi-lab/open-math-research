import OddBudget
import Mathlib.Tactic.NormNum

/-! Exact four-row arithmetic. The second-normal odd shared-donor
shortfall leaves three individual formats, not an infinite tail. -/
namespace RectangularH3.Four
open Gale

theorem odd_four_expected {b c : ℕ} (hE : deficit 4 b c = L 4 b+2) :
    expected 4 b c=3*b-4 := by
  unfold deficit L at hE
  omega

theorem four_odd_pressure {b c m : ℕ} (h : Strict 4 b c)
    (hE : deficit 4 b c = L 4 b+2) (hab : 4+b=2*m+1) (hm : 5 ≤ m)
    (hc : (expected 4 b c-c)*(m-1)<c) :
    (b,c)=(11,25) ∨ (b,c)=(25,66) ∨ (b,c)=(27,72) := by
  let r := expected 4 b c
  let d := r-c
  have hr : r=3*b-4 := odd_four_expected hE
  have hr' : r+13=6*m := by omega
  obtain ⟨hcr,hcrit⟩ := odd_critical_budget h hE hab
  change c≤r at hcr
  change 2*c≤2*(d*(m-1))+d at hcrit
  change d*(m-1)<c at hc
  have hrc : c+d=r := Nat.add_sub_of_le hcr
  have hdm : d*(m-1)+d=d*m := by
    calc
      d*(m-1)+d = d*((m-1)+1) := by rw [Nat.mul_add,Nat.mul_one]
      _ = d*m := by rw [show m-1+1=m by omega]
  have hlow : d*m<r := by omega
  have hupp : 2*r≤d*(2*m+1) := by
    calc
      2*r=2*c+2*d := by rw [← hrc,Nat.mul_add]
      _≤(2*(d*(m-1))+d)+2*d := Nat.add_le_add_right hcrit _
      _=d*(2*m+1) := by
        let t := m-1
        have ht : m=t+1 := by dsimp [t]; omega
        change 2*(d*t)+d+2*d=_
        rw [ht]
        ring
  have hdₗ : 4≤d := by
    by_contra! hₗ
    have h₃ : d≤3 := by omega
    have h' := Nat.mul_le_mul_right (2*m+1) h₃
    omega
  have hdᵤ : d≤5 := by
    by_contra! hᵤ
    have h₆ : 6≤d := by omega
    have h' := Nat.mul_le_mul_right m h₆
    omega
  have hd : d=4 ∨ d=5 := by omega
  rcases hd with h4|h5
  · rw [h4] at hlow hupp
    exact Or.inl (Prod.ext (by omega) (by omega))
  · rw [h5] at hlow hupp
    have h' : m=14 ∨ m=15 := by omega
    rcases h' with rfl|rfl
    · exact Or.inr (Or.inl (Prod.ext (by omega) (by omega)))
    · exact Or.inr (Or.inr (Prod.ext (by omega) (by omega)))

theorem four_seven_second_critical {c : ℕ} (hE : deficit 4 7 c = L 4 7+2) :
    c=13 := by
  have hr : expected 4 7 c=17 := by simpa using odd_four_expected hE
  have hden : 0 < 4+7+c-2 := by omega
  have hu := (_root_.ceilDiv_le_iff_le_mul hden).mp (show expected 4 7 c≤17 from hr.le)
  have hl : ¬(4*7*c≤(4+7+c-2)*16) := by
    intro hh
    have he := (_root_.ceilDiv_le_iff_le_mul hden).mpr hh
    change expected 4 7 c≤16 at he
    omega
  have hident : 4+7+c-2=c+9 := by omega
  rw [hident,Nat.add_mul] at hu hl
  omega

#print axioms four_odd_pressure
#print axioms four_seven_second_critical
end RectangularH3.Four
