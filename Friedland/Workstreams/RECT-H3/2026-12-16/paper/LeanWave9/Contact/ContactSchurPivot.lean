import ContactBordered
import Mathlib.Data.Matrix.Block

namespace RectangularH3.Contact
open Polynomial
variable {K H I J : Type*} [Field K] [Fintype H] [Fintype J] [DecidableEq H]

def stackRows {R : Type*} (A : Matrix H H R) (C : Matrix I H R) : Matrix (H ⊕ I) H R :=
  fun i j => i.elim (fun i => A i j) (fun i => C i j)

def stackCols {R : Type*} (A : Matrix H H R) (B : Matrix H J R) : Matrix H (H ⊕ J) R :=
  fun i j => j.elim (A i) (B i)

omit [Fintype J] in
/-- Concrete denominator-cleared Schur identity, over the coefficient
ring of a polynomial family. -/
theorem schur_pivot_factorization (A : Matrix H H K[X]) (B : Matrix H J K[X])
    (C : Matrix I H K[X]) (D : Matrix I J K[X]) (E : Matrix H H K[X])
    (d : K[X]) (hA : A * E = d • 1) (hD : C * (E * B) = d • D) :
    d • Matrix.fromBlocks A B C D =
      stackRows A C * stackCols (d • (1 : Matrix H H K[X])) (E * B) := by
  have he : stackRows A C * stackCols (d • (1 : Matrix H H K[X])) (E * B) =
      Matrix.fromBlocks (A * (d • (1 : Matrix H H K[X]))) (A * (E * B)) (C * (d • (1 : Matrix H H K[X]))) (C * (E * B)) := by
    ext (i|i) (j|j) <;> rfl
  rw [he,← Matrix.mul_assoc A E B,hA,hD,Matrix.fromBlocks_smul]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]


/-- Schur pivot over a nonvanishing scalar gives the first-order
kernel lift directly for the actual four-block matrix. -/
theorem schur_pivot_kernel_lift (t : K) (A : Matrix H H K[X]) (B : Matrix H J K[X])
    (C : Matrix I H K[X]) (D : Matrix I J K[X]) (E : Matrix H H K[X])
    (d : K[X]) (hd : d.eval t ≠ 0)
    (hA : A * E = d • 1) (hA' : E * A = d • 1) (hD : C * (E * B) = d • D)
    (x : H ⊕ J → K) (hx : (evalMatrix t (Matrix.fromBlocks A B C D)).mulVec x = 0) :
    ∃ y : H ⊕ J → K, (jetMatrix t (Matrix.fromBlocks A B C D)).mulVec x =
      (evalMatrix t (Matrix.fromBlocks A B C D)).mulVec y := by
  have hv : evalMatrix t (1 : Matrix H H K[X]) = 1 := by
    ext i j
    simp [Matrix.map_apply,Matrix.one_apply,apply_ite]
  have hEA := congrArg (evalMatrix t) hA'
  rw [evalMatrix_mul,evalMatrix_smul,hv] at hEA
  have hₗ : Function.Injective (evalMatrix t (stackRows A C)).mulVec := by
    intro v w he
    have he' : (evalMatrix t A).mulVec v = (evalMatrix t A).mulVec w := by
      funext i
      exact congrFun he (.inl i)
    have ht := congrArg (evalMatrix t E).mulVec he'
    rw [Matrix.mulVec_mulVec,hEA,Matrix.smul_mulVec,Matrix.one_mulVec,
      Matrix.mulVec_mulVec,hEA,Matrix.smul_mulVec,Matrix.one_mulVec] at ht
    exact smul_right_injective _ hd ht
  have hᵣ : Function.Surjective (evalMatrix t (stackCols (d • (1 : Matrix H H K[X])) (E * B))).mulVec := by
    intro v
    refine ⟨Sum.elim (fun i => v i / d.eval t) (fun _ => 0),?_⟩
    have hEq : evalMatrix t (stackCols (d • (1 : Matrix H H K[X])) (E * B)) =
      stackCols (d.eval t • (1 : Matrix H H K)) (evalMatrix t (E * B)) := by
      ext i (j|j)
      · change evalMatrix t (d • (1 : Matrix H H K[X])) i j =
          (d.eval t • (1 : Matrix H H K)) i j
        rw [evalMatrix_smul,hv]
      · rfl
    rw [hEq]
    funext i
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,stackCols,Sum.elim_inl,
      Sum.elim_inr,mul_zero,Finset.sum_const_zero,add_zero]
    have hs := congrFun (Matrix.smul_mulVec (d.eval t) (1 : Matrix H H K)
      (fun j => v j / d.eval t)) i
    simp only [Matrix.one_mulVec,Pi.smul_apply,smul_eq_mul] at hs
    exact hs.trans (by rw [mul_comm,div_mul_cancel₀ _ hd])
  exact polynomial_chart_kernel_lift t _ d _ _ hd
    (schur_pivot_factorization A B C D E d hA hD) hₗ hᵣ x hx

#print axioms schur_pivot_kernel_lift

/-- All pivot-bordered (r+1)-minors vanish identically; only the r-pivot
has to be nonzero at t. Produces a genuine first-order kernel lift. -/
theorem rank_minors_kernel_lift (t : K) (A : Matrix H H K[X]) (B : Matrix H J K[X])
    (C : Matrix I H K[X]) (D : Matrix I J K[X]) (hd : A.det.eval t ≠ 0)
    (hz : ∀ i j, (Matrix.fromBlocks A
        (fun k (_ : Unit) => B k j) (fun (_ : Unit) k => C i k)
        (fun (_ : Unit) (_ : Unit) => D i j)).det = 0)
    (x : H ⊕ J → K) (hx : (evalMatrix t (Matrix.fromBlocks A B C D)).mulVec x = 0) :
    ∃ y : H ⊕ J → K, (jetMatrix t (Matrix.fromBlocks A B C D)).mulVec x =
      (evalMatrix t (Matrix.fromBlocks A B C D)).mulVec y := by
  have ha : A.det ≠ 0 := by
    intro h
    rw [h,eval_zero] at hd
    exact hd rfl
  exact schur_pivot_kernel_lift t A B C D A.adjugate A.det hd
    (Matrix.mul_adjugate A) (Matrix.adjugate_mul A) (all_bordered_minors_schur A B C D ha hz) x hx

#print axioms rank_minors_kernel_lift
end RectangularH3.Contact
