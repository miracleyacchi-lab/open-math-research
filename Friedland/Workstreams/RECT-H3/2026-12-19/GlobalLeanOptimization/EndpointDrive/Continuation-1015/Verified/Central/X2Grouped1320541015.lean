import EarlyGroupedGate0411

namespace RectangularH3.Backwards107
open scoped BigOperators
open EarlyTransport46

/-- Literal, unbalanced owner packet witness with the original legal edges.
This is precisely the old Grouped gate, not the new central mark gate. -/
def x2_grouped54_M1015 (i : Fin 13) : ℕ := (#[11,15,11,15,13,14,12,13,11,15,10,15,11] : Array ℕ)[i.val]!
def x2_grouped54_d1015 (i : Fin 13) : Fin 9 := (#[6,6,6,8,7,6,5,4,6,5,5,6,2] : Array (Fin 9))[i.val]!
def x2_grouped54_A1015 (i g : Fin 13) : ℕ :=
  ((#[#[0,0,0,0,0,0,0,0,0,0,0,0,11],#[7,0,0,0,0,0,0,0,0,0,0,0,8],#[0,0,0,0,0,0,0,11,0,0,0,0,0],#[0,0,15,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,13,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,14,0,0],#[0,0,0,0,0,0,0,0,12,0,0,0,0],#[0,0,0,0,0,6,0,0,0,0,0,7,0],#[11,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,15,0,0,0,0],#[0,0,0,0,10,0,0,0,0,0,0,0,0],#[7,0,0,0,0,0,0,0,0,0,8,0,0],#[0,0,0,0,0,0,0,0,0,0,11,0,0]] : Array (Array ℕ))[i.val]!)[g.val]!

theorem x2_132054_grouped_budget1015 :
    GroupedBudget0411 20 54 166 x2_grouped54_M1015 x2_grouped54_d1015 x2_grouped54_A1015 := by
  unfold GroupedBudget0411 groupedQuota0411
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem x2_132054_old_grouped_hit1015 : activeGroupedHit0411 13 20 54 := by
  unfold activeGroupedHit0411 ActiveGroupedGate0411
  rw [show expected 13 20 54=166 by decide +kernel]
  exact ⟨x2_grouped54_M1015,9,x2_grouped54_d1015,x2_grouped54_A1015,x2_132054_grouped_budget1015⟩

#print axioms x2_132054_grouped_budget1015
#print axioms x2_132054_old_grouped_hit1015
end RectangularH3.Backwards107
