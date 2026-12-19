import G29PLUKernelLine

namespace RectangularH3
open Matrix

/-- Reuse one rectangular PLU certificate both for the leading square and
for the exact kernel representative. No full second dense product is needed. -/
theorem g29_finSucc_kernel_line_of_rect_plu {K : Type*} [Field K]
    {n : ℕ} (e : Equiv.Perm (Fin n))
    (B U : Matrix (Fin n) (Fin (n+1)) K) (L : Matrix (Fin n) (Fin n) K)
    (hB : B.submatrix e id = L * U)
    (hL : L.IsLowerTriangular) (hU : (U.submatrix id Fin.castSucc).IsUpperTriangular)
    (hLd : ∀ i, L i i ≠ 0) (hUd : ∀ i, U i i.castSucc ≠ 0)
    (q : Fin (n+1) → K) (hq : U *ᵥ q = 0) (hqlast : q (Fin.last n) = 1)
    (u : Fin (n+1) → K) (hu : B *ᵥ u = 0) :
    u = u (Fin.last n) • q := by
  have hBsub : (B.submatrix id Fin.castSucc).submatrix e id =
      L * (U.submatrix id Fin.castSucc) := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin (n+1)) K => M.submatrix id Fin.castSucc) hB
    rw [Matrix.submatrix_mul _ _ id id Fin.castSucc Function.bijective_id] at h
    exact h
  have hP := g29_plu_mulVec_injective e _ L _ hBsub hL hU hLd hUd
  have hqB : B *ᵥ q = 0 := by
    have h : (B.submatrix e id) *ᵥ q = 0 := by
      rw [hB, ← Matrix.mulVec_mulVec, hq, Matrix.mulVec_zero]
    funext i
    have h' := congrFun h (e.symm i)
    change (B *ᵥ q) (e (e.symm i)) = 0 at h'
    simpa using h'
  exact g29_finSucc_kernel_line_of_leading_injective B hP q hqB hqlast u hu

#print axioms g29_finSucc_kernel_line_of_rect_plu
end RectangularH3
