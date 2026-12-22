import CenteredRunMomentBridge
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open scoped BigOperators
namespace RectangularH3.Centered.Histogram

private theorem countP_as_sum {α : Type} (p : α → Bool) (l : List α) :
    l.countP p = (l.map (fun x => if p x then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : p x = true <;> simp [h,ih,Nat.add_comm]

theorem paddedCount_list (xs : List Nat) (e t : Nat) :
    paddedCount e xs.get t = if t=0 then e else xs.countP (fun w => decide (t≤w)) := by
  by_cases ht : t=0
  · simp [ht,paddedCount]
  simp only [paddedCount,if_neg ht]
  rw [above, countP_as_sum]
  rw [Finset.card_filter]
  rw [←List.sum_ofFn]
  change (List.ofFn fun i : Fin xs.length =>
      (fun w : Nat => if t≤w then 1 else 0) xs[i.val]).sum = _
  rw [List.ofFn_getElem_eq_map xs (fun w : Nat => if t≤w then 1 else 0)]
  simp only [decide_eq_true_eq]

theorem expanded_paddedCount (xs : List (Nat × Nat)) (e t : Nat) :
    paddedCount e (expandRuns xs).get t=paddedRuns e t xs := by
  simp only [paddedCount_list,paddedRuns,count_expandRuns]

/-- The exact acceptance path for the residual receivers.
Only the weights and multiplicities of constant runs enter the
certificate. Equality of the physical decoder is the existing run theorem. -/
theorem ticket_run_support_capacity (p q : List (Bool × Nat))
    (d₁ d₂ e K : Nat) (hp : admissibleBlocks d₁ 0 p) (hq : admissibleBlocks d₂ 0 q)
    (ok : runSupportCheck (ticketRuns d₁ true 0 0 p) (ticketRuns d₂ false 0 0 q) K e=true)
    (t : Nat) (ht : t≤K+1) :
    paddedCount e (ticketEach d₁ true 0 0 (expandBits p)).get t +
      paddedCount e (ticketEach d₂ false 0 0 (expandBits q)).get (K+1-t)≤e := by
  rw [ticketEach_eq_expandRuns d₁ true p 0 0 hp, ticketEach_eq_expandRuns d₂ false q 0 0 hq,
    expanded_paddedCount,expanded_paddedCount]
  exact paddedRuns_of_check _ _ _ _ ok _ ht

#print axioms ticket_run_support_capacity
end RectangularH3.Centered.Histogram
