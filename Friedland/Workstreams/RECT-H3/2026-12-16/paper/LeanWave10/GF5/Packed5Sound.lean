import Packed5Core
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin

namespace RectangularH3.Packed5
open scoped BigOperators
abbrev F := ZMod 5

def matrix (A : Tree) (m n : Nat) : Matrix (Fin m) (Fin n) F :=
  fun i j => (entry A i j : F)

theorem dots_cast (A B : Tree) (i j k : Nat) :
    (dots A B i j k : F) = ∑ t : Fin k, (entry A i t : F) * (entry B t j : F) := by
  induction k with
  | zero => simp [dots]
  | succ k ih =>
    rw [dots, Nat.cast_add, Nat.cast_mul, ih, Fin.sum_univ_castSucc]
    rfl

theorem mul_of_rows {A B C : Tree} {m k n : Nat}
    (h : ∀ i : Fin m, checkRow A B C k n i = true) :
    matrix A m k * matrix B k n = matrix C m n := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ t : Fin k, (entry A i t : F) * (entry B t j : F)) = (entry C i j : F)
  rw [← dots_cast, ← ZMod.natCast_mod _ 5, checkedRow (h i) j.isLt, ZMod.natCast_mod]

theorem mul_zero_of_mod {A B : Tree} {m k n : Nat}
    (h : ∀ (i : Fin m) (j : Fin n), dots A B i j k % 5 = 0) :
    matrix A m k * matrix B k n = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ t : Fin k, (entry A i t : F) * (entry B t j : F)) = 0
  rw [← dots_cast, ← ZMod.natCast_mod _ 5, h i j, Nat.cast_zero]

theorem mul_one_of_mod {A B : Tree} {n k : Nat}
    (h : ∀ (i j : Fin n), dots A B i j k % 5 = if i.val = j.val then 1 else 0) :
    matrix A n k * matrix B k n = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  change (∑ t : Fin k, (entry A i t : F) * (entry B t j : F)) = _
  rw [← dots_cast, ← ZMod.natCast_mod _ 5, h i j]
  by_cases h' : i = j
  · subst j; simp
  · have he : i.val ≠ j.val := fun hh => h' (Fin.ext hh)
    simp [h',he]

#print axioms mul_of_rows
end RectangularH3.Packed5
