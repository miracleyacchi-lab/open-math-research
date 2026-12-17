import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

open scoped Polynomial Matrix
namespace RectangularH3.Paper
open Module Polynomial
section
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

theorem matrix_eigenvector_of_root70 (M : Matrix I I K) (z : K) (hz : M.charpoly.IsRoot z) :
    ∃ v : I → K, Module.End.HasEigenvector M.mulVecLin z v := by
  let A := Matrix.scalar I z - M
  have hd : A.det = 0 := (Matrix.eval_charpoly M z).symm.trans hz
  have hi : ¬ Function.Injective (fun v => A *ᵥ v) := by
    intro h
    have hu := (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_injective_iff_isUnit.mp h)
    rw [hd] at hu
    exact not_isUnit_zero hu
  obtain ⟨x,y,hxy,hne⟩ := Function.not_injective_iff.mp hi
  let v := x-y
  have hv0 : A.mulVecLin v = 0 := by
    change A.mulVecLin (x-y)=0
    rw [map_sub, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hxy, sub_self]
  have hsc : Matrix.scalar I z = z • (1 : Matrix I I K) := by
    ext i j
    by_cases h : i=j <;> simp [Matrix.scalar, h]
  refine ⟨v, Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, sub_ne_zero.mpr hne⟩⟩
  change M *ᵥ v = z • v
  change (Matrix.scalar I z-M) *ᵥ v=0 at hv0
  rw [Matrix.sub_mulVec,hsc,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero] at hv0
  exact hv0.symm

theorem matrix_eigenbasis_of_split_separable70 (M : Matrix I I K)
    (hs : M.charpoly.Splits) (hsep : M.charpoly.Separable) :
    ∃ (b : Basis I K (I → K)) (mu : I → K), Function.Injective mu ∧
      ∀ j, M *ᵥ (b j) = mu j • (b j) := by
  classical
  let R := M.charpoly.roots.toFinset
  have hcard : Fintype.card I = Fintype.card R := by
    rw [Fintype.card_coe]
    change Fintype.card I = M.charpoly.roots.toFinset.card
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep), ← hs.natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim]
  let e : I ≃ R := Fintype.equivOfCardEq hcard
  let mu : I → K := fun i => (e i).val
  have hmu : Function.Injective mu := fun _ _ h => e.injective (Subtype.ext h)
  have hr (i : I) : M.charpoly.IsRoot (mu i) :=
    (Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mp
      (Multiset.mem_toFinset.mp (e i).property)
  choose v hv using fun i => matrix_eigenvector_of_root70 M (mu i) (hr i)
  have hli : LinearIndependent K v :=
    Module.End.eigenvectors_linearIndependent' M.mulVecLin mu hmu v hv
  let basis := basisOfLinearIndependentOfCardEqFinrank' (K:=K) v hli
    (Module.finrank_fintype_fun_eq_card K).symm
  refine ⟨basis,mu,hmu,fun j => ?_⟩
  have hbj : basis j = v j := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) j
  rw [hbj]
  exact Module.End.mem_eigenspace_iff.mp (hv j).1

#print axioms matrix_eigenvector_of_root70
#print axioms matrix_eigenbasis_of_split_separable70
end
end RectangularH3.Paper
