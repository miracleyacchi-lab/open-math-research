import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
open Matrix
open scoped BigOperators
namespace RectangularH3.FBOriginalV24

variable {K N U D P H : Type*} [CommRing K]
variable [Fintype N] [Fintype U] [Fintype D] [Fintype P] [Fintype H]
variable [DecidableEq N] [DecidableEq D]

/-- The literal sparse coefficient matrix of the augmented interpolation map.
    Its entries only use a single entry of A,B,C or zero. -/
def augmentMatrix (A : Matrix N U K) (B : Matrix P D K)
    (C : H → Matrix N D K) : Matrix (N × D) ((U × D) ⊕ ((N × P) ⊕ H)) K :=
  fun j i => match i with
    | .inl ud => if j.2=ud.2 then A j.1 ud.1 else 0
    | .inr (.inl np) => if j.1=np.1 then B np.2 j.2 else 0
    | .inr (.inr h) => C h j.1 j.2

/-- Flatten the physical precomposition matrices and chosen scalar velocities. -/
def augmentInput (X : Matrix U D K) (Y : Matrix N P K) (l : H → K) :
    ((U × D) ⊕ ((N × P) ⊕ H)) → K :=
  fun i => match i with
    | .inl ud => X ud.1 ud.2
    | .inr (.inl np) => Y np.1 np.2
    | .inr (.inr h) => l h

theorem augmentMatrix_apply
    (A : Matrix N U K) (B : Matrix P D K) (C : H → Matrix N D K)
    (X : Matrix U D K) (Y : Matrix N P K) (l : H → K) (n : N) (d : D) :
    (augmentMatrix A B C).mulVec (augmentInput X Y l) (n,d) =
    (A * X + Y * B + (∑ i, l i • C i)) n d := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    augmentMatrix, augmentInput, Matrix.add_apply, Matrix.mul_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 (u : U) : (∑ x : D, (if d = x then A n u else 0) * X u x) = A n u * X u d := by
    rw [Finset.sum_eq_single d]
    · simp
    · intro x _ ne
      simp [Ne.symm ne]
    · simp
  have h2 : (∑ x : N, ∑ p : P, (if n = x then B p d else 0) * Y x p) =
      ∑ p : P, Y n p * B p d := by
    rw [Finset.sum_eq_single n]
    · simp [mul_comm]
    · intro x _ ne
      simp [Ne.symm ne]
    · simp
  rw [h2]
  simp only [h1]
  rw [add_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

/-- The original interpolation formula, if onto, gives surjectivity of this exact coefficient matrix. -/
theorem augmentMatrix_surjective
    (A : Matrix N U K) (B : Matrix P D K) (C : H → Matrix N D K)
    (onto : ∀ R : Matrix N D K, ∃ X : Matrix U D K, ∃ Y : Matrix N P K,
      ∃ l : H → K, A*X+Y*B+(∑ i,l i • C i)=R) :
    Function.Surjective (augmentMatrix A B C).mulVec := by
  intro R
  obtain ⟨X,Y,l,h⟩ := onto (fun n d => R (n,d))
  refine ⟨augmentInput X Y l,?_⟩
  funext j
  rcases j with ⟨n,d⟩
  rw [augmentMatrix_apply, h]

/-- Conversely, matrix surjectivity solves the actual matrix formula. -/
theorem augmentMatrix_formula_of_surjective
    (A : Matrix N U K) (B : Matrix P D K) (C : H → Matrix N D K)
    (onto : Function.Surjective (augmentMatrix A B C).mulVec) :
    ∀ R : Matrix N D K, ∃ X : Matrix U D K, ∃ Y : Matrix N P K,
      ∃ l : H → K, A*X+Y*B+(∑ i,l i • C i)=R := by
  intro R
  obtain ⟨v,hv⟩ := onto (fun j => R j.1 j.2)
  let X : Matrix U D K := fun u d => v (.inl (u,d))
  let Y : Matrix N P K := fun n p => v (.inr (.inl (n,p)))
  let l : H → K := fun h => v (.inr (.inr h))
  have eq : augmentInput X Y l = v := by
    funext j
    rcases j with j | (j|j) <;> rfl
  refine ⟨X,Y,l,?_⟩
  ext n d
  rw [←augmentMatrix_apply,eq,hv]

#print axioms augmentMatrix_apply
#print axioms augmentMatrix_surjective
#print axioms augmentMatrix_formula_of_surjective
end RectangularH3.FBOriginalV24
