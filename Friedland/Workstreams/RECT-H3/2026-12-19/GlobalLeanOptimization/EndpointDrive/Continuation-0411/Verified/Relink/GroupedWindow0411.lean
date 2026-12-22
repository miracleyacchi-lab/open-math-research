import EarlyGroupedGate0411
import OddT4NotCyclic0338

namespace RectangularH3.EarlyTransport46
open scoped BigOperators Nat
open RectangularH3.Backwards107
private def U (i : Fin 7) : ℕ := (#[0,4,3,0,5,2,3] : Array ℕ)[i.val]!
private def M (m : ℕ) (i : Fin 7) : ℕ := m-1+U i
private def d (i : Fin 7) : Fin 5 := (#[1,4,0,2,4,2,0] : Array (Fin 5))[i.val]!
private def A (m : ℕ) (i g : Fin 7) : ℕ :=
  if i=0 ∧ g=4 then m-1
  else if i=1 ∧ g=0 then m+3
  else if i=2 ∧ g=5 then m+2
  else if i=3 ∧ g=6 then m-7
  else if i=3 ∧ g=1 then 6
  else if i=4 ∧ g=3 then m+4
  else if i=5 ∧ g=4 then 3
  else if i=5 ∧ g=1 then m-2
  else if i=6 ∧ g=2 then m+2
  else 0


/-- The grouped budget is a literal arithmetic witness to the new gate.
The geometry of this interval was already independently accepted. Only
membership in the new exact predicate is checked here. -/
private theorem grouped_budget (x : Fin 6) :
    GroupedBudget0411 (2*(27+x.val)+1) (2*(27+x.val)+10) (7*(27+x.val)+10)
      (M (27+x.val)) d (A (27+x.val)) := by
  unfold GroupedBudget0411 groupedQuota0411
  revert x
  decide +kernel

theorem grouped_hit_odd_t4_a7l10_0411 {m : ℕ} (hm : 27≤m) (hu : m≤32) :
    activeGroupedHit0411 7 (2*m+1) (2*m+10) := by
  unfold activeGroupedHit0411 ActiveGroupedGate0411
  rw [odd_t4_a7_rank_ten0338 (by omega) (by omega)]
  let x : Fin 6 := ⟨m-27,by omega⟩
  have he : 27+x.val=m := by dsimp [x]; omega
  have hb := grouped_budget x
  rw [he] at hb
  exact ⟨M m,5,d,A m,hb⟩

#print axioms grouped_hit_odd_t4_a7l10_0411
end RectangularH3.EarlyTransport46
