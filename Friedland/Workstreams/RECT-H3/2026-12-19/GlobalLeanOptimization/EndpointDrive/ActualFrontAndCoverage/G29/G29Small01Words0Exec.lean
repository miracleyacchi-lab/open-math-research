import G29Small01Words0
import Mathlib.Data.List.Sort
import Mathlib.Data.Bool.Basic

namespace RectangularH3.External.G29.Small01.Bank0
open RectangularH3.Krylov
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000

def portableSorted (i : Fin remain) : List (Fin remain) :=
  ((tailCols i).filter fun j => exactScaledNat i j != 0).insertionSort (· ≤ ·)

theorem portableSorted_eq (i : Fin remain) : portableSorted i = sortedNZ i := by
  exact (List.mergeSort_eq_insertionSort (· ≤ ·) _).symm

def portablePacked (i : Fin remain) : Nat :=
  pack22 ((portableSorted i).map fun j => (j.val,exactScaledNat i j))

def checkPortable (lo len : Nat) : Bool :=
  (List.range len).all fun k =>
    let i : Fin remain := Fin.ofNat remain (lo+k)
    decide ((portableSorted i).length≤16 ∧ portablePacked i=expectedPacked i)

theorem checkPortable_eq (lo len : Nat) : checkPortable lo len = checkWordRange lo len := by
  unfold checkPortable checkWordRange
  apply congrArg (List.all (List.range len))
  funext k
  apply Bool.decide_congr
  simp only [portablePacked,packedActual,portableSorted_eq]

#print axioms checkPortable_eq
end
end RectangularH3.External.G29.Small01.Bank0
