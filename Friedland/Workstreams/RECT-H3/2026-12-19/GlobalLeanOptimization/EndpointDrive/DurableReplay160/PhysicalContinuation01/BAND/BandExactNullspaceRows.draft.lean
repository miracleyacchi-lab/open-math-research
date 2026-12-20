import BandRowOperations
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace RectangularH3.LowDeficit.BAND

open Matrix
open scoped Matrix BigOperators

variable {K I C F P : Type*} [Field K] [Fintype I] [Fintype C]
  [Fintype F] [Fintype P] [DecidableEq F] [DecidableEq P]

/-- Completeness check for a recorded nullspace. The stored free-coordinate
rows must give identity, the basis columns must lie in the actual kernel,
and an isolating left multiplier must separate every pivot coordinate.
The result determines the unique reconstruction of a literal covector. -/
theorem exact_of_free_and_pivot
    (A : Matrix I C K) (N : Matrix C F K) (L : Matrix P I K)
    (e : P ⊕ F ≃ C)
    (hN : A * N = 0)
    (hfree : N.submatrix (fun f => e (.inr f)) id = 1)
    (hpiv : (L * A).submatrix (fun p => p) (fun p => e (.inl p)) = 1)
    (x : C → K) (hx : A.mulVec x = 0) :
    N.mulVec (fun f => x (e (.inr f))) = x := by
  let f : F → K := fun j => x (e (.inr j))
  let z := x - N.mulVec f
  have hzfree (j : F) : z (e (.inr j)) = 0 := by
    have h := congrFun (congrArg (fun M : Matrix F F K => M.mulVec f) hfree) j
    change (N.mulVec f) (e (.inr j)) = (1 : Matrix F F K).mulVec f j at h
    rw [Matrix.one_mulVec] at h
    change x (e (.inr j)) - N.mulVec f (e (.inr j)) = 0
    exact sub_eq_zero.mpr h.symm
  have hNz : A.mulVec (N.mulVec f) = 0 := by
    rw [Matrix.mulVec_mulVec, hN, Matrix.zero_mulVec]
  have hz : A.mulVec z = 0 := by
    rw [show z = x - N.mulVec f from rfl, Matrix.mulVec_sub, hx, hNz, sub_zero]
  have hL : (L*A).mulVec z = 0 := by
    rw [← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
  have hzp (p : P) : z (e (.inl p)) = 0 := by
    have hsum : ((L*A).mulVec z) p =
        (((L*A).submatrix id (fun j : P => e (.inl j))).mulVec
          (fun j => z (e (.inl j)))) p := by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
      rw [← e.sum_comp, Fintype.sum_sum_type]
      simp [hzfree]
    have hh := congrFun hL p
    rw [hsum, hpiv, Matrix.one_mulVec] at hh
    exact hh
  funext k
  obtain ⟨s,rfl⟩ := e.surjective k
  cases s with
  | inl p => exact (sub_eq_zero.mp (hzp p)).symm
  | inr q => exact (sub_eq_zero.mp (hzfree q)).symm

#print axioms exact_of_free_and_pivot
end RectangularH3.LowDeficit.BAND
