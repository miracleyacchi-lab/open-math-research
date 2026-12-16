import PencilWideGate
import OddBudgetArith21
import PencilOddTail

namespace RectangularH3.ShortPencil.Wide

def OddGate (a b c r : ℕ) : Prop := c%2=1 ∧ OddBudget a b (c/2) r

instance (a b c r : ℕ) : Decidable (OddGate a b c r) := by
  unfold OddGate
  infer_instance

def OddCertified (a b c : ℕ) : Prop :=
  let r := expected a b c
  OddGate a b c r ∨ OddGate a c b r ∨ OddGate b c a r

instance (a b c : ℕ) : Decidable (OddCertified a b c) := by
  unfold OddCertified
  infer_instance

theorem odd_gate_grid {a b c r : ℕ} (h : OddGate a b c r) : GridSpan a b c r := by
  obtain ⟨ho,hb⟩ := h
  obtain ⟨_,hab,t,s,ht,ha,hs,hp,hm,hsingle⟩ := odd_budget_optimal.mp hb
  have hc : 2*(c/2)+1=c := by omega
  have H := Hetero.grid_odd_tail (n:=c/2) (r:=r) ht ha hab hs hm hp hsingle
  rwa [hc] at H

theorem odd_certified_grid {a b c : ℕ} (h : OddCertified a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h|h|h
  · exact odd_gate_grid h
  · exact Boundary.Matching.swap_last (odd_gate_grid h)
  · exact Boundary.Matching.swap_first (Boundary.Matching.swap_last (odd_gate_grid h))

#print axioms odd_gate_grid
#print axioms odd_certified_grid
end RectangularH3.ShortPencil.Wide
