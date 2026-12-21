import BandExactNullspaceRows
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators

variable {K I C P F : Type*} [Field K] [Fintype C]
  [Fintype P] [Fintype F] [DecidableEq F]

/-- A square physical submatrix suffices for source-kernel reconstruction.
The full actual annihilation is not asserted, only the portion on selected
rows already checked by the consumer's certificate. -/
theorem kernel_reconstruct_of_selected_injective1200
    (A : Matrix I C K) (N : Matrix C F K)
    (e : P ⊕ F ≃ C) (s : P → I)
    (hfree : N.submatrix (fun f => e (.inr f)) id = 1)
    (hAN : A.submatrix s id * N = 0)
    (hinj : Function.Injective (A.submatrix s (fun p => e (.inl p))).mulVec)
    (x : C → K) (hx : A.mulVec x = 0) :
    N.mulVec (fun f => x (e (.inr f))) = x := by
  let f : F → K := fun j => x (e (.inr j))
  let z := x - N.mulVec f
  have hzfree (j : F) : z (e (.inr j)) = 0 := by
    have h := congrFun (congrArg (fun M : Matrix F F K => M.mulVec f) hfree) j
    change (N.mulVec f) (e (.inr j)) = (1 : Matrix F F K).mulVec f j at h
    rw [Matrix.one_mulVec] at h
    exact sub_eq_zero.mpr h.symm
  have hs : (A.submatrix s id).mulVec x = 0 := by
    funext p
    exact congrFun hx (s p)
  have hNz : (A.submatrix s id).mulVec (N.mulVec f) = 0 := by
    rw [Matrix.mulVec_mulVec, hAN, Matrix.zero_mulVec]
  have hz : (A.submatrix s id).mulVec z = 0 := by
    rw [show z = x - N.mulVec f from rfl, Matrix.mulVec_sub, hs, hNz, sub_zero]
  have hsum (p : P) : ((A.submatrix s id).mulVec z) p =
        ((A.submatrix s (fun j => e (.inl j))).mulVec
          (fun j => z (e (.inl j)))) p := by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    rw [← e.sum_comp, Fintype.sum_sum_type]
    simp [hzfree]
  have hzp : (fun (p : P) => z (e (.inl p))) = 0 := by
    apply hinj
    rw [Matrix.mulVec_zero]
    funext p
    rw [← hsum, hz]
  funext k
  obtain ⟨j,rfl⟩ := e.surjective k
  cases j with
  | inl p => exact (sub_eq_zero.mp (congrFun hzp p)).symm
  | inr q => exact (sub_eq_zero.mp (hzfree q)).symm

/-- Check invertibility of a physical selected minor from measured triangular
factors. There is no inverse computation and no determinant evaluation. -/
theorem selected_injective_of_triangular_product1200 [LinearOrder P]
    (M B U : Matrix P P K) (hM : M = B * U)
    (hB : B.IsLowerTriangular) (hU : U.IsUpperTriangular)
    (hBd : ∀ i, B i i ≠ 0) (hUd : ∀ i, U i i ≠ 0) :
    Function.Injective M.mulVec := by
  apply Matrix.mulVec_injective_of_det_ne_zero
  rw [hM, Matrix.det_mul, Matrix.det_of_isLowerTriangular B hB,
    Matrix.det_of_isUpperTriangular hU]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hBd i))
    (Finset.prod_ne_zero_iff.mpr (fun i _ => hUd i))

#print axioms kernel_reconstruct_of_selected_injective1200
#print axioms selected_injective_of_triangular_product1200
end RectangularH3.LowDeficit.BAND
