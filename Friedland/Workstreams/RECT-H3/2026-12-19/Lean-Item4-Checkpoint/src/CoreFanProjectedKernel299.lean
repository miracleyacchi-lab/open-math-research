import CoreFanLowTransverse287
import Mathlib.LinearAlgebra.Matrix.Rank

namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial Matrix LinearMap Module RectangularH3.Contact
noncomputable section

theorem fan_polynomial_projected_kernel287 {σ I J W : Type*}
    [Fintype I] [Fintype J] [Fintype W]
    (A : Matrix I J (MvPolynomial σ ℂ)) (B : Matrix W J (MvPolynomial σ ℂ)) :
    ∃ d : ℕ, ∃ Q : Matrix (Fin d) W (MvPolynomial σ ℂ),
      Generic (fun x => ker ((Q.map (eval x)).mulVecLin) =
        (ker ((A.map (eval x)).mulVecLin)).map ((B.map (eval x)).mulVecLin)) := by
  classical
  obtain ⟨s,U,hU⟩ := fan_kernel_frame287 A
  let T := B * U
  obtain ⟨d,V,hV⟩ := fan_kernel_frame287 T.transpose
  refine ⟨d,V.transpose,(hU.and hV).mono ?_⟩
  rintro x ⟨hx,hy⟩
  have hT : T.map (eval x) = B.map (eval x) * U.map (eval x) := by
    exact Matrix.map_mul
  let N := T.map (eval x)
  let M := V.map (eval x)
  change range M.mulVecLin = ker ((T.transpose.map (eval x)).mulVecLin) at hy
  rw [Matrix.transpose_map] at hy
  have he : range N.mulVecLin =
      (ker (A.map (eval x)).mulVecLin).map (B.map (eval x)).mulVecLin := by
    rw [← hx, ← LinearMap.range_comp, ← Matrix.mulVecLin_mul, ← hT]
  rw [← he,Matrix.transpose_map]
  change ker M.transpose.mulVecLin = range N.mulVecLin
  have hh : N.transpose * M = 0 := by
    ext i j
    have hj : M.col j ∈ range M.mulVecLin := by
      rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨j,rfl⟩
    rw [hy] at hj
    exact congrFun (LinearMap.mem_ker.mp hj) i
  have hh' : M.transpose * N = 0 := by
    have h := congrArg Matrix.transpose hh
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,Matrix.transpose_zero] using h
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    change M.transpose *ᵥ (N *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec,hh',Matrix.zero_mulVec]
  · have hN := N.transpose.mulVecLin.finrank_range_add_finrank_ker
    have hM := M.transpose.mulVecLin.finrank_range_add_finrank_ker
    change N.transpose.rank + _ = _ at hN
    change M.transpose.rank + _ = _ at hM
    rw [← hy, ← Matrix.rank,Matrix.rank_transpose] at hN
    rw [Matrix.rank_transpose] at hM
    change N.rank = _
    omega

#print axioms fan_polynomial_projected_kernel287
end
end RectangularH3.FortyEight.SmallWide
