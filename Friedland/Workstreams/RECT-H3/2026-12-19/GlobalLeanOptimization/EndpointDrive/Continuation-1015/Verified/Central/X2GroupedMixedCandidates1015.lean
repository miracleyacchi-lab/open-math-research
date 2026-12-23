import EarlyGroupedGate0411
namespace RectangularH3.Backwards107
open scoped BigOperators
open EarlyTransport46

def x2_grouped131646_M1015 (i : Fin 13) : ℕ := (#[10,10,10,10,10,11,10,11,10,10,11,10,9] : Array ℕ)[i.val]!
def x2_grouped131646_d1015 (i : Fin 13) : Fin 6 := (#[4,4,4,4,5,5,5,5,4,5,5,3,3] : Array (Fin 6))[i.val]!
def x2_grouped131646_A1015 (i g : Fin 13) : ℕ :=
  ((#[#[0,0,0,0,0,0,0,0,0,0,0,0,10],#[0,0,0,0,0,0,0,5,5,0,0,0,0],#[0,0,0,0,0,0,0,0,5,0,0,0,5],#[0,0,0,0,0,0,0,0,0,0,5,0,5],#[0,10,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,11,0,0,0],#[0,0,0,0,10,0,0,0,0,0,0,0,0],#[11,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,10,0],#[0,0,10,0,0,0,0,0,0,0,0,0,0],#[0,0,0,11,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,6,4,0,0,0,0,0,0],#[0,0,0,0,0,0,9,0,0,0,0,0,0]] : Array (Array ℕ))[i.val]!)[g.val]!

theorem x2_131646_grouped_budget1015 :
    GroupedBudget0411 16 46 132 x2_grouped131646_M1015 x2_grouped131646_d1015 x2_grouped131646_A1015 := by
  unfold GroupedBudget0411 groupedQuota0411
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem x2_131646_old_grouped_hit1015 : activeGroupedHit0411 13 16 46 := by
  unfold activeGroupedHit0411 ActiveGroupedGate0411
  rw [show expected 13 16 46=132 by decide +kernel]
  exact ⟨x2_grouped131646_M1015,6,x2_grouped131646_d1015,x2_grouped131646_A1015,x2_131646_grouped_budget1015⟩

#print axioms x2_131646_grouped_budget1015
#print axioms x2_131646_old_grouped_hit1015

def x2_grouped132149_M1015 (i : Fin 13) : ℕ := (#[11,15,11,15,11,15,11,15,11,15,10,15,11] : Array ℕ)[i.val]!
def x2_grouped132149_d1015 (i : Fin 13) : Fin 6 := (#[5,5,5,5,5,5,5,5,5,4,4,5,1] : Array (Fin 6))[i.val]!
def x2_grouped132149_A1015 (i g : Fin 13) : ℕ :=
  ((#[#[0,0,0,0,11,0,0,0,0,0,0,0,0],#[8,0,0,0,7,0,0,0,0,0,0,0,0],#[11,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,15,0,0],#[0,0,11,0,0,0,0,0,0,0,0,0,0],#[7,0,0,0,0,0,0,0,0,0,8,0,0],#[0,0,0,0,0,0,0,0,11,0,0,0,0],#[0,0,0,0,0,0,15,0,0,0,0,0,0],#[0,0,11,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,15],#[0,0,0,0,0,0,0,0,0,0,0,0,10],#[0,0,0,0,0,0,7,0,8,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,8,3,0]] : Array (Array ℕ))[i.val]!)[g.val]!

theorem x2_132149_grouped_budget1015 :
    GroupedBudget0411 21 49 166 x2_grouped132149_M1015 x2_grouped132149_d1015 x2_grouped132149_A1015 := by
  unfold GroupedBudget0411 groupedQuota0411
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem x2_132149_old_grouped_hit1015 : activeGroupedHit0411 13 21 49 := by
  unfold activeGroupedHit0411 ActiveGroupedGate0411
  rw [show expected 13 21 49=166 by decide +kernel]
  exact ⟨x2_grouped132149_M1015,6,x2_grouped132149_d1015,x2_grouped132149_A1015,x2_132149_grouped_budget1015⟩

#print axioms x2_132149_grouped_budget1015
#print axioms x2_132149_old_grouped_hit1015
end RectangularH3.Backwards107
