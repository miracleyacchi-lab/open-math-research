import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FinCases
namespace RectangularH3.FirstAxes.SixOne

/-- Eliminate the original two residues and the unique high even owner
from the odd receiver's physical capacity; all arithmetic is over Nat. -/
theorem odd_actual_budget_d1
    {k s Ki KB U : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (hU : U = 6 ∨ U = 7)
    (hzero : s = 0 → k-1 ≤ Ki ∧ Ki ≤ k)
    (hone : s = 1 → Ki = k)
    (htwo : s = 2 → k ≤ Ki ∧ Ki ≤ k+1)
    (hHigh : s = 2 → Ki = k+1 → KB ≠ k+1) :
    let b := 3*k+s
    let pB := if s=0 ∧ KB=k then 2 else if s=2 ∧ KB=k+1 then 3 else 0
    let pA := b-Ki-pB
    let K := Ki+1
    k ≤ K ∧ 2 ≤ pA ∧ pA ≤ 2*k+2 ∧ pA ≤ 2*b ∧ K*U ≤ 2*b+pA := by
  have cases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases cases with rfl|rfl|rfl
  · obtain ⟨h0,h1⟩ := hzero rfl
    dsimp only
    by_cases hb : KB = k <;> rcases hU with rfl|rfl <;>
      simp [hb, Nat.mul_comm _ 6, Nat.mul_comm _ 7] <;> omega
  · have h1 := hone rfl
    dsimp only
    rcases hU with rfl|rfl <;>
      simp [Nat.mul_comm _ 6, Nat.mul_comm _ 7] <;> omega
  · obtain ⟨h0,h1⟩ := htwo rfl
    dsimp only
    by_cases hb : KB = k+1
    · have hnot : Ki ≠ k+1 := fun hi => hHigh rfl hi hb
      rcases hU with rfl|rfl <;>
        simp [hb,Nat.mul_comm _ 6,Nat.mul_comm _ 7] <;> omega
    · rcases hU with rfl|rfl <;>
        simp [hb,Nat.mul_comm _ 6,Nat.mul_comm _ 7] <;> omega

#print axioms odd_actual_budget_d1
end RectangularH3.FirstAxes.SixOne
