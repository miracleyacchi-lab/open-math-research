import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring
namespace RectangularH3.Second
open Matrix
open scoped BigOperators
variable {I J F : Type*} [Fintype J] [DecidableEq I] [Field F]
def reduceAt (M : Matrix I J F) (row : I) (col : J) (inv : F) : Matrix I J F :=
  fun i j => if i = row then inv * M row j else M i j - M i col * (inv * M row j)
theorem reduceAt_zero_iff (M : Matrix I J F) (row : I) (col : J) (inv : F)
    (hinv : inv ≠ 0) (v : J → F) :
    (reduceAt M row col inv).mulVec v = 0 ↔ M.mulVec v = 0 := by
  have h (i : I) : (reduceAt M row col inv).mulVec v i =
      if i = row then inv * M.mulVec v row
      else M.mulVec v i - M i col * (inv * M.mulVec v row) := by
    by_cases hi : i = row
    · simp [Matrix.mulVec, dotProduct, reduceAt, hi, Finset.mul_sum, mul_assoc]
    · simp [Matrix.mulVec, dotProduct, reduceAt, hi, Finset.mul_sum,
        sub_mul, mul_assoc, Finset.sum_sub_distrib]
  constructor
  · intro hz
    have hz0 := congrFun hz row
    rw [h, if_pos rfl] at hz0
    have hr : M.mulVec v row = 0 := (mul_eq_zero.mp hz0).resolve_left hinv
    funext i
    by_cases hi : i = row
    · subst i; exact hr
    have hz' := congrFun hz i
    rw [h, if_neg hi, hr, mul_zero, mul_zero, sub_zero] at hz'
    exact hz'
  · intro hM
    funext i
    simp only [h, hM, Pi.zero_apply, mul_zero, sub_zero, ite_self]
def replayReduced (M : Matrix I J F) : List (I × J × F) → Matrix I J F
  | [] => M
  | (i,j,b)::steps => replayReduced (reduceAt M i j b) steps
theorem replayReduced_zero_iff (M : Matrix I J F) (steps : List (I × J × F))
    (hsteps : ∀ op ∈ steps, op.2.2 ≠ 0) (v : J → F) :
    (replayReduced M steps).mulVec v = 0 ↔ M.mulVec v = 0 := by
  induction steps generalizing M with
  | nil => rfl
  | cons op tail ih =>
    obtain ⟨i,j,b⟩ := op
    rw [replayReduced, ih _ (fun op hm => hsteps op (List.mem_cons_of_mem _ hm)),
      reduceAt_zero_iff _ _ _ _ (hsteps _ (List.mem_cons_self ..))]
theorem replay_full_column_kernel_zero [DecidableEq J]
    (M : Matrix I J F) (steps : List (I × J × F))
    (hsteps : ∀ op ∈ steps, op.2.2 ≠ 0)
    (row : J → I)
    (hrows : ∀ j k, replayReduced M steps (row j) k = if k = j then 1 else 0) :
    ∀ v : J → F, M.mulVec v = 0 → v = 0 := by
  intro v hv
  have hr := (replayReduced_zero_iff M steps hsteps v).mpr hv
  funext j
  have hj := congrFun hr (row j)
  simpa [Matrix.mulVec, dotProduct, hrows, ite_mul, Finset.sum_ite_eq'] using hj
#print axioms replay_full_column_kernel_zero
end RectangularH3.Second
