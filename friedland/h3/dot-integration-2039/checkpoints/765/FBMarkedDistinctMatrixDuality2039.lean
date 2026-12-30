import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Lean.Elab.Tactic.Omega

/- SOURCE ONLY. Rectangular finite matrix duality used to apply existing
actual `common_polynomial_surjective` to literal transposes of the
physical conormal equation matrices. No new common polynomial theorem
or arbitrary rank witness. -/
namespace RectangularH3.FBOriginalV24
open Matrix Module
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

/-- Injectivity of the exact equation matrix implies surjectivity of
its literal transpose. The matrices need not be square. -/
theorem fbDistinctTransposeSurjOfInj2039 (M : Matrix I J K)
    (inj : Function.Injective M.mulVec) : Function.Surjective M.transpose.mulVec := by
  classical
  have hker : M.mulVecLin.ker=⊥:=LinearMap.ker_eq_bot.mpr inj
  have rk:=LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hker,finrank_bot,add_zero,Module.finrank_pi] at rk
  change M.rank=Fintype.card J at rk
  have hr : finrank K ↥M.transpose.mulVecLin.range=finrank K (J→K):=by
    rw [Module.finrank_pi]
    change M.transpose.rank=Fintype.card J
    rw [Matrix.rank_transpose]
    exact rk
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hr)

/-- A common surjective evaluation of the literal transpose gives the
original equation matrix injective at that SAME tuple. -/
theorem fbDistinctInjOfTransposeSurj2039 (M : Matrix I J K)
    (surj : Function.Surjective M.transpose.mulVec) : Function.Injective M.mulVec := by
  classical
  have htop : M.transpose.mulVecLin.range=⊤:=LinearMap.range_eq_top.mpr surj
  have rk : M.transpose.rank=Fintype.card J:=by
    change finrank K ↥M.transpose.mulVecLin.range=Fintype.card J
    rw [htop,finrank_top,Module.finrank_pi]
  rw [Matrix.rank_transpose] at rk
  have h:=LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_pi] at h
  change M.rank+finrank K ↥M.mulVecLin.ker=Fintype.card J at h
  have hk : M.mulVecLin.ker=⊥:=Submodule.finrank_eq_zero.mp (by omega)
  exact LinearMap.ker_eq_bot.mp hk

#print axioms fbDistinctTransposeSurjOfInj2039
#print axioms fbDistinctInjOfTransposeSurj2039
end RectangularH3.FBOriginalV24
