import BandActualFront
import Mathlib.Tactic.Ring

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators

section
variable {K I J : Type*} [Field K] [DecidableEq I]

/-- This is full-row elimination on the actual finite-field equations. The
source C++ omits a pivot suffix only where an echelon invariant justifies it. -/
def eliminateRow (src dst : I) (q : K) (M : Matrix I J K) : Matrix I J K :=
  fun i j => if i = dst then M dst j - q * M src j else M i j

theorem eliminateRow_mulVec [Fintype J]
    (M : Matrix I J K) (src dst : I) (q : K) (v : J → K) (i : I) :
    (eliminateRow src dst q M).mulVec v i =
      if i = dst then M.mulVec v dst - q*M.mulVec v src else M.mulVec v i := by
  by_cases hi : i = dst
  · subst i
    simp only [eliminateRow, Matrix.mulVec, dotProduct, if_true]
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  · simp [eliminateRow, Matrix.mulVec, dotProduct, hi]

theorem eliminateRow_zero_iff [Fintype J]
    (M : Matrix I J K) {src dst : I} (hne : src ≠ dst) (q : K) (v : J → K) :
    (eliminateRow src dst q M).mulVec v = 0 ↔ M.mulVec v = 0 := by
  constructor
  · intro h
    have hsrc : M.mulVec v src = 0 := by
      simpa only [eliminateRow_mulVec, if_neg hne, Pi.zero_apply] using congrFun h src
    funext i
    have hi := congrFun h i
    simp only [eliminateRow_mulVec, Pi.zero_apply] at hi
    by_cases hd : i = dst
    · subst i
      simpa only [if_true, hsrc, mul_zero, sub_zero] using hi
    · simpa only [if_neg hd] using hi
  · intro h
    funext i
    simp only [eliminateRow_mulVec, h, Pi.zero_apply, mul_zero, sub_zero, ite_self]

def scaleRow (i₀ : I) (q : K) (M : Matrix I J K) : Matrix I J K :=
  fun i j => if i = i₀ then q * M i j else M i j

theorem scaleRow_mulVec [Fintype J] (M : Matrix I J K)
    (i₀ : I) (q : K) (v : J → K) (i : I) :
    (scaleRow i₀ q M).mulVec v i =
      if i = i₀ then q * M.mulVec v i else M.mulVec v i := by
  by_cases hi : i = i₀
  · subst i
    simp [scaleRow, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  · simp [scaleRow, Matrix.mulVec, dotProduct, hi]

theorem scaleRow_zero_iff [Fintype J] (M : Matrix I J K)
    (i₀ : I) {q : K} (hq : q ≠ 0) (v : J → K) :
    (scaleRow i₀ q M).mulVec v = 0 ↔ M.mulVec v = 0 := by
  constructor
  · intro h
    funext i
    have hh := congrFun h i
    rw [scaleRow_mulVec] at hh
    by_cases hi : i = i₀
    · simp only [if_pos hi, Pi.zero_apply] at hh
      exact (mul_eq_zero.mp hh).resolve_left hq
    · simpa only [if_neg hi] using hh
  · intro h
    funext i
    simp only [scaleRow_mulVec, h, Pi.zero_apply, mul_zero, ite_self]

theorem reindexRows_zero_iff [Fintype J]
    (M : Matrix I J K) (e : Equiv.Perm I) (v : J → K) :
    (M.submatrix e id).mulVec v = 0 ↔ M.mulVec v = 0 := by
  constructor
  · intro h
    funext i
    simpa [Matrix.mulVec, dotProduct] using congrFun h (e.symm i)
  · intro h
    funext i
    exact congrFun h (e i)

end

#print axioms eliminateRow_zero_iff
#print axioms scaleRow_zero_iff
#print axioms reindexRows_zero_iff
end RectangularH3.LowDeficit.BAND
