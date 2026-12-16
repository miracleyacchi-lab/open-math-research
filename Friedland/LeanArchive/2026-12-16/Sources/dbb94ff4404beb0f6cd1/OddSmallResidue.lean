import OddNear
import Mathlib.Tactic.NormNum

/-! Exact and tiny integer residue for the same-color switch construction.
No matrix problem is tested here. -/
namespace RectangularH3.Four
open Gale
variable {a b c m : ℕ}

theorem odd_shortfall_small (h : Strict a b c) (ha : 5 ≤ a)
    (hE : deficit a b c = L a b + 2) (hab : a+b = 2*m+1) (hm : m < 9)
    (hc : (expected a b c-c)*(m-1)<c) : a=6 ∧ b=11 ∧ c=43 := by
  have hb := h.ordered₁
  have cases : b=a+1 ∨ b=a+3 ∨ (a=5 ∧ b=10) ∨ (a=5 ∧ b=12) ∨ (a=6 ∧ b=11) := by omega
  rcases cases with h₁|h₃|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have he := odd_near_has_slack h hE (v := 0) (by omega) (by omega)
    exact (not_le_of_gt hc (by rwa [show m=a by omega])).elim
  · have he := odd_near_has_slack h hE (v := 1) (by omega) (by omega)
    exact (not_le_of_gt hc (by rwa [show m=a+1 by omega])).elim
  · have hm' : m=7 := by omega
    subst m
    have ⟨hh,hs⟩ := odd_critical_budget h hE hab
    change 50-expected 5 10 c = 15 at hE
    omega
  · have hm' : m=8 := by omega
    subst m
    have ⟨hh,hs⟩ := odd_critical_budget h hE hab
    change 60-expected 5 12 c = 17 at hE
    omega
  · have hm' : m=8 := by omega
    subst m
    have ⟨hh,hs⟩ := odd_critical_budget h hE hab
    change 66-expected 6 11 c = 17 at hE
    exact ⟨rfl,rfl,by omega⟩

theorem broad_odd_switch_or_residue (h : Strict a b c) (ha : 5 ≤ a)
    (hE : deficit a b c = L a b + 2) (hab : a+b = 2*m+1)
    (hc : (expected a b c-c)*(m-1)<c) :
    (9 ≤ m ∧ m+2 ≤ b) ∨ (a=6 ∧ b=11 ∧ c=43) := by
  by_cases hm : m < 9
  · exact Or.inr (odd_shortfall_small h ha hE hab hm hc)
  · left
    refine ⟨by omega,?_⟩
    by_contra! hn
    have hb := h.ordered₁
    have he := odd_near_has_slack h hE (v := 0) (by omega) (by omega)
    exact not_le_of_gt hc (by rwa [show m=a by omega])

#print axioms odd_shortfall_small
#print axioms broad_odd_switch_or_residue
end RectangularH3.Four
