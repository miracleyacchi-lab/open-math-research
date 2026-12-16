import Mathlib.Algebra.Group.Fin.Basic

namespace RectangularH3.MatchingCaseThree

/-- Neighbors are the nonzero offsets 1 through q. -/
def edgeOffset {a q : ℕ} (h : q < a) (j : Fin q) : Fin a :=
  ⟨j.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt j.isLt) h⟩

theorem edgeOffset_injective {a q : ℕ} (h : q < a) :
    Function.Injective (edgeOffset h) := by
  intro i j hij
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val hij))

def receiver {a q : ℕ} [NeZero a] (h : q < a) (donor : Fin a) (j : Fin q) :
    Fin a := donor + edgeOffset h j

theorem receiver_unique {a q : ℕ} [NeZero a] (h : q < a) (donor : Fin a) :
    Function.Injective (receiver h donor) := by
  intro i j hj
  apply edgeOffset_injective h
  exact add_left_cancel hj

theorem receiver_ne_donor {a q : ℕ} [NeZero a] (h : q < a) (donor : Fin a) (j : Fin q) :
    receiver h donor j ≠ donor := by
  intro hj
  have hz : donor + edgeOffset h j = donor + 0 := by simpa [receiver] using hj
  have hy := congrArg Fin.val (add_left_cancel hz)
  simp [edgeOffset] at hy

/-- Every offset, in particular the first matched edge, is a permutation
of receivers, with a two-sided inverse given by subtracting the offset. -/
def edgePermutation {a q : ℕ} [NeZero a] (h : q < a) (j : Fin q) :
    Fin a ≃ Fin a where
  toFun donor := receiver h donor j
  invFun recv := recv - edgeOffset h j
  left_inv donor := by simp [receiver]
  right_inv recv := by simp [receiver]

#print axioms receiver_unique
#print axioms receiver_ne_donor
#print axioms edgePermutation
end RectangularH3.MatchingCaseThree
