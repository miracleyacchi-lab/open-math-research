import Mathlib

namespace RectangularH3.ElevenCore

/-- A checked left inverse certifies a trivial kernel for a rectangular
matrix. The certificate generator need not be trusted. -/
theorem kernel_zero_of_left_inverse
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {K : Type*} [Field K]
    (A : Matrix κ ι K) (C : Matrix ι κ K)
    (h : C * A = 1) (z : ι → K)
    (hz : A.mulVec z = 0) : z = 0 := by
  calc
    z = (1 : Matrix ι ι K).mulVec z := by simp
    _ = (C * A).mulVec z := by rw [h]
    _ = C.mulVec (A.mulVec z) := by rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [hz]; simp

#print axioms kernel_zero_of_left_inverse

end RectangularH3.ElevenCore
