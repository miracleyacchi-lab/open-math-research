import PaperCoreCommonGuard70
import PaperSmallCoreTriSeed68
open scoped Polynomial
namespace RectangularH3.Paper.SmallSeam
open RectangularH3.Paper RectangularH3.PaperArc65

noncomputable def matrixLine70 {I : Type*} (A B : Matrix I I ℂ) : Matrix I I ℂ[X] :=
  Matrix.of fun i j => Polynomial.C (A i j) + Polynomial.X * Polynomial.C (B i j)

theorem matrixLine_zero70 {I : Type*} (A B : Matrix I I ℂ) : evalM 0 (matrixLine70 A B) = A := by
  ext i j
  change (Polynomial.C (A i j) + Polynomial.X * Polynomial.C (B i j)).eval 0 = A i j
  simp

theorem seed_guard_origin70 (b s : ℕ) (hs : 0 < s) (U V : Matrix (Fin b) (Fin b) ℂ)
    (W : Fin 4 → Matrix (Fin b) (Fin b) ℂ) :
    (commonRelativeGuard70 (matrixLine70 1 U) (matrixLine70 1 V)
      (fun i => matrixLine70 (triSeed68 b ((i.val+1)*s) 2) (W i))).eval 0 ≠ 0 := by
  apply (commonRelativeGuard_eval70 _ _ _ 0).2
  constructor
  · rw [matrixLine_zero70,Matrix.det_one]
    exact one_ne_zero
  · intro i
    rw [matrixLine_zero70,matrixLine_zero70,matrixLine_zero70,Matrix.adjugate_one,
      Matrix.one_mul,triSeed_sub_one68]
    exact triSeed_separable68 (Nat.mul_pos (Nat.succ_pos _) hs) 1

#print axioms seed_guard_origin70
end RectangularH3.Paper.SmallSeam
