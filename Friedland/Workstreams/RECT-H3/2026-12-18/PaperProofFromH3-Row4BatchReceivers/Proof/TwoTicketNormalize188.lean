import TwoTicketShared186

namespace RectangularH3.SmallWide.Split186
open Matrix
open RectangularH3.SmallWide.RepChart153
noncomputable section

variable {R K N D : Type*} [CommRing R] [Fintype K]
variable [DecidableEq K] [DecidableEq D]

def normalizedFrame (e : N ≃ K ⊕ D) (U : Matrix K D R) : Matrix N D R :=
  (Matrix.fromRows U (1 : Matrix D D R)).submatrix e id

/-- The right inverse is a compact certificate that the pivot is invertible. -/
theorem det_ne_of_rightInverse {n : Type*} [Fintype n] [DecidableEq n] [Nontrivial R]
    {P Q : Matrix n n R} (h : P * Q = 1) : P.det ≠ 0 := by
  have h' := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at h'
  intro hz
  rw [hz, zero_mul] at h'
  exact zero_ne_one h'

/-- Linear certificate for the normalized upper block suffices;
the adjugate is never numerically evaluated. -/
theorem rawKernelFrame_of_normalized (Z : Matrix K N R) (e : N ≃ K ⊕ D)
    (U : Matrix K D R) (h : pivotLeft Z e * U = -pivotRight Z e) :
    rawKernelFrame Z e = (pivotLeft Z e).det • normalizedFrame e U := by
  have hs := congrArg (fun A => (pivotLeft Z e).adjugate * A) h
  rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_neg] at hs
  unfold rawKernelFrame pivotKernel normalizedFrame
  rw [← hs]
  ext i j
  change Matrix.fromRows ((pivotLeft Z e).det • U)
    ((pivotLeft Z e).det • (1 : Matrix D D R)) (e i) j =
      (pivotLeft Z e).det * Matrix.fromRows U (1 : Matrix D D R) (e i) j
  cases e i <;> rfl

theorem det_ne_of_row_scale {F n : Type*} [Field F] [Fintype n] [DecidableEq n]
    {A B : Matrix n n F} (f g : n → F)
    (hf : ∀ i, f i ≠ 0)
    (h : ∀ i j, f i * A i j = g i * B i j) (hA : A.det ≠ 0) : B.det ≠ 0 := by
  have he : (Matrix.of (fun i j => f i * A i j)).det =
      (Matrix.of (fun i j => g i * B i j)).det := by
    congr 1
    ext i j
    exact h i j
  rw [Matrix.det_mul_column, Matrix.det_mul_column] at he
  intro hz
  rw [hz, mul_zero] at he
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hf i) hA he

theorem det_ne_of_col_scale {F n : Type*} [Field F] [Fintype n] [DecidableEq n]
    {A B : Matrix n n F} (f g : n → F)
    (hf : ∀ i, f i ≠ 0)
    (h : ∀ i j, f j * A i j = g j * B i j) (hA : A.det ≠ 0) : B.det ≠ 0 := by
  have hAt : Aᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hBt : Bᵀ.det ≠ 0 := det_ne_of_row_scale f g hf (fun i j => h j i) hAt
  rwa [Matrix.det_transpose] at hBt

#print axioms rawKernelFrame_of_normalized
#print axioms det_ne_of_row_scale
#print axioms det_ne_of_col_scale
end
end RectangularH3.SmallWide.Split186
