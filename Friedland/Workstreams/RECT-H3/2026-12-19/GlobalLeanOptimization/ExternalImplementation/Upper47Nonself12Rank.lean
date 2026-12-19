import Upper47Nonself12Data
import Mathlib.Tactic.FinCases

namespace RectangularH3.External.Upper47
open Matrix
set_option maxRecDepth 3500
set_option maxHeartbeats 2200000

def first8 : Fin 8 → Fin 29 := Fin.castLE (by decide)

def markedLeftInv : Matrix (Fin 8) (Fin 8) (ZMod 1009) :=
  ![![313, 568, 786, 834, 181, 53, 10, 663],
    ![897, 398, 789, 761, 916, 992, 367, 106],
    ![972, 977, 428, 590, 705, 814, 355, 904],
    ![784, 323, 819, 393, 241, 917, 321, 682],
    ![347, 942, 722, 457, 62, 413, 764, 530],
    ![757, 755, 720, 953, 941, 796, 986, 684],
    ![230, 195, 944, 852, 667, 348, 491, 807],
    ![0, 55, 382, 911, 937, 374, 44, 35]]

theorem marked_left_inv :
    markedLeftInv * upper47Marked25Nonself12.submatrix first8 id = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem upper47_marked_25_nonself12_full :
    LinearMap.ker upper47Marked25Nonself12.mulVecLin = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  intro x y h
  change upper47Marked25Nonself12.mulVec x = upper47Marked25Nonself12.mulVec y at h
  have hs : (upper47Marked25Nonself12.submatrix first8 id).mulVec x =
      (upper47Marked25Nonself12.submatrix first8 id).mulVec y := by
    funext i
    exact congrFun h (first8 i)
  have h' := congrArg (fun v => markedLeftInv.mulVec v) hs
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, marked_left_inv,
    Matrix.one_mulVec, Matrix.one_mulVec] at h'
  exact h'

#print axioms upper47_marked_25_nonself12_full
end RectangularH3.External.Upper47
