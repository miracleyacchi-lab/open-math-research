import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Complex.Basic
namespace RectangularH3.EvenDivisor
open Matrix Module
open scoped BigOperators Matrix
noncomputable section
/-- The actual coordinate rank identity, abstracted only from the
expensive reducible concrete subspace type to avoid repeated
elaboration of its basis. -/
theorem coordinate_rank_nullity1442 {V I J:Type*}
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [Fintype I] [Fintype J] [DecidableEq J]
    (b:Basis J ℂ V) (A:V→ₗ[ℂ](I→ℂ)) (M:Matrix I J ℂ)
    (hE:∀ r u,M r u=A (b u) r) :
    Module.finrank ℂ (LinearMap.ker A)+M.rank=Module.finrank ℂ V := by
  classical
  let C:=A.comp b.equivFun.symm.toLinearMap
  have hM : M=C.toMatrix' := by
    apply Matrix.ext
    intro r u
    rw [LinearMap.toMatrix'_apply]
    change M r u=A (b.equivFun.symm (Pi.single u 1)) r
    have hu : b.equivFun.symm (Pi.single u 1)=b u := by
      apply b.equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      funext v
      rw [b.equivFun_self]
      by_cases hv:u=v
      · subst v;simp
      · simp [hv,Ne.symm hv]
    rw [hu]
    exact hE r u
  have hRange : LinearMap.range M.mulVecLin=LinearMap.range A := by
    rw [hM]
    change LinearMap.range (Matrix.toLin' C.toMatrix')=LinearMap.range A
    rw [Matrix.toLin'_toMatrix']
    exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr b.equivFun.symm.surjective)
  rw [Matrix.rank,hRange,add_comm]
  exact A.finrank_range_add_finrank_ker

#print axioms coordinate_rank_nullity1442
end
end RectangularH3.EvenDivisor
