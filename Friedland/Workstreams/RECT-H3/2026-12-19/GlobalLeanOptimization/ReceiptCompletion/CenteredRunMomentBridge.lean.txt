import CenteredTicketRunRead
import CenteredCapacityGate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

open scoped BigOperators
namespace RectangularH3.Centered.Histogram

def runMoment (xs : List (Nat × Nat)) : Nat :=
  (xs.map fun x => x.2*(x.1-1)).sum

def runMax (xs : List (Nat × Nat)) : Nat :=
  xs.foldr (fun x m => max x.1 m) 0

def runLength (xs : List (Nat × Nat)) : Nat := (xs.map Prod.snd).sum

theorem expanded_length (xs : List (Nat × Nat)) :
    (expandRuns xs).length=runLength xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [expandRuns, List.flatMap_cons, List.length_append,
      List.length_replicate, runLength, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

theorem expanded_moment (xs : List (Nat × Nat)) :
    ((expandRuns xs).map fun w => w-1).sum=runMoment xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [expandRuns, List.flatMap_cons, List.map_append, List.map_replicate,
      List.sum_append, List.sum_replicate, nsmul_eq_mul, runMoment, List.map_cons,
      List.sum_cons] at ih ⊢
    rw [ih]
    rfl

theorem expanded_le_max (xs : List (Nat × Nat)) (w : Nat)
    (hw : w∈expandRuns xs) : w≤runMax xs := by
  induction xs with
  | nil => simp [expandRuns] at hw
  | cons x xs ih =>
    change w∈List.replicate x.2 x.1++expandRuns xs at hw
    change w≤max x.1 (runMax xs)
    rcases List.mem_append.mp hw with h | h
    · have he : w=x.1 := List.eq_of_mem_replicate h
      rw [he]
      exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- The degree and first moment of physical labels are obtained from compressed
blocks. The cap proof does not evaluate a raw expanded label list. -/
theorem run_capacity_gate (xs ys : List (Nat × Nat)) (e K W Z T U : Nat)
    (hW : runMax xs≤W) (hZ : runMax ys≤Z)
    (hT : runMoment xs≤T) (hU : runMoment ys≤U)
    (ok : capacityByBounds (runLength xs) (runLength ys) e K W Z T U=true)
    (t : Nat) (ht : t≤K+1) :
    paddedCount e (expandRuns xs).get t + paddedCount e (expandRuns ys).get (K+1-t)≤e := by
  have hmx : ∀ i : Fin (expandRuns xs).length, (expandRuns xs).get i≤W :=
    fun i => (expanded_le_max xs _ (List.get_mem _ i)).trans hW
  have hmy : ∀ i : Fin (expandRuns ys).length, (expandRuns ys).get i≤Z :=
    fun i => (expanded_le_max ys _ (List.get_mem _ i)).trans hZ
  have htx : (∑ i : Fin (expandRuns xs).length, ((expandRuns xs).get i-1))≤T := by
    rw [←List.sum_ofFn]
    change (List.ofFn (fun i : Fin (expandRuns xs).length => (fun a : Nat => a-1) (expandRuns xs)[i.val])).sum≤T
    rw [List.ofFn_getElem_eq_map (expandRuns xs) (fun a : Nat => a-1), expanded_moment]
    exact hT
  have hty : (∑ i : Fin (expandRuns ys).length, ((expandRuns ys).get i-1))≤U := by
    rw [←List.sum_ofFn]
    change (List.ofFn (fun i : Fin (expandRuns ys).length => (fun a : Nat => a-1) (expandRuns ys)[i.val])).sum≤U
    rw [List.ofFn_getElem_eq_map (expandRuns ys) (fun a : Nat => a-1), expanded_moment]
    exact hU
  exact paddedCount_of_capacityByBounds _ _ hmx hmy htx hty (by simpa only [expanded_length] using ok) t ht

theorem ticket_run_capacity_gate (p q : List (Bool × Nat)) (d₁ d₂ e K W Z T U : Nat)
    (hp : admissibleBlocks d₁ 0 p) (hq : admissibleBlocks d₂ 0 q)
    (hW : runMax (ticketRuns d₁ true 0 0 p)≤W)
    (hZ : runMax (ticketRuns d₂ false 0 0 q)≤Z)
    (hT : runMoment (ticketRuns d₁ true 0 0 p)≤T)
    (hU : runMoment (ticketRuns d₂ false 0 0 q)≤U)
    (ok : capacityByBounds (runLength (ticketRuns d₁ true 0 0 p))
      (runLength (ticketRuns d₂ false 0 0 q)) e K W Z T U=true)
    (t : Nat) (ht : t≤K+1) :
    paddedCount e (ticketEach d₁ true 0 0 (expandBits p)).get t +
      paddedCount e (ticketEach d₂ false 0 0 (expandBits q)).get (K+1-t)≤e := by
  rw [ticketEach_eq_expandRuns d₁ true p 0 0 hp, ticketEach_eq_expandRuns d₂ false q 0 0 hq]
  exact run_capacity_gate _ _ _ _ _ _ _ _ hW hZ hT hU ok t ht

#print axioms ticket_run_capacity_gate
end RectangularH3.Centered.Histogram
