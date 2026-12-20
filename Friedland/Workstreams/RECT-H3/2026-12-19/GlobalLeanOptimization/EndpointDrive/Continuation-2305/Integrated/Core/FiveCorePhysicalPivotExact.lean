import FiveCorePhysicalPairFinite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix Module
open scoped BigOperators

theorem physicalBlockChart_onto_kernel
    (x : Fin R → Fin a → ℂ) (y : Fin R → Fin b → ℂ)
    (e : Fin R ⊕ Fin H ≃ Fin a × Fin b)
    (hd : (physicalPivotBlock x y e).det ≠ 0) :
    Function.Injective (rawBlockRadials x y)ᵀ.mulVec ∧
      Function.Surjective (physicalBlockChart x y e).mulVec ∧
      LinearMap.range (rawBlockRadials x y)ᵀ.mulVecLin =
        LinearMap.ker (physicalBlockChart x y e).mulVecLin := by
  let A := rawBlockRadials x y
  let P := physicalBlockChart x y e
  let B := physicalPivotBlock x y e
  let C := A.submatrix id (e ∘ Sum.inr)
  have hB : Function.Surjective B.mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  have hinj : Function.Injective Aᵀ.mulVec := by
    apply original_injective_of_submatrix Aᵀ (e ∘ Sum.inl) (Equiv.refl (Fin R))
    change Function.Injective Bᵀ.mulVec
    exact physical_inj_of_transpose_surj _ (by simpa only [Matrix.transpose_transpose] using hB)
  have hfree (k j : Fin H) :
      P k (e (.inr j)) = (B.det • (1 : Matrix (Fin H) (Fin H) ℂ)) j k := by
    change physicalPivotCols B C (e.symm (e (.inr j))) k = _
    rw [e.symm_apply_apply]
    rfl
  have hsur : Function.Surjective P.mulVec := by
    intro v
    let u (i : Fin a × Fin b) := Sum.elim (fun _ => 0) (fun j => B.det⁻¹ * v j) (e.symm i)
    refine ⟨u,?_⟩
    funext k
    change (∑ j, P k j * u j) = v k
    rw [← e.sum_comp (fun j => P k j * u j), Fintype.sum_sum_type]
    simp only [hfree,u,e.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,mul_zero,
      Finset.sum_const_zero,zero_add,Matrix.smul_apply,smul_eq_mul, Matrix.one_apply, mul_ite,
      zero_mul,ite_mul, Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [mul_one,← mul_assoc,mul_inv_cancel₀ hd,one_mul]
  have hAnn : A * Pᵀ = 0 := by
    apply Matrix.ext
    intro i k
    have hv := congrFun (congrFun (physicalPivotCols_annihilate B C) i) k
    change (∑ j : Fin R ⊕ Fin H,
      (Matrix.of fun i j => Sum.elim (fun t => B i t) (fun t => C i t) j)
        i j * physicalPivotCols B C j k) = 0 at hv
    change (∑ j, A i j * P k j) = 0
    rw [← e.sum_comp (fun j => A i j * P k j)]
    convert hv using 1
    apply Finset.sum_congr rfl
    intro j _
    change A i (e j) * physicalPivotCols B C (e.symm (e j)) k = _
    rw [e.symm_apply_apply]
    cases j <;> rfl
  have hsize : R + H = Fintype.card (Fin a × Fin b) := by
    simpa using Fintype.card_congr e
  refine ⟨hinj,hsur,?_⟩
  let X := Aᵀ.mulVecLin
  let Y := P.mulVecLin
  change LinearMap.range X = LinearMap.ker Y
  have hp : Y.comp X = 0 := by
    have ht : P * Aᵀ = 0 := by simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_zero] using congrArg Matrix.transpose hAnn
    change P.mulVecLin.comp Aᵀ.mulVecLin = 0
    rw [← Matrix.mulVecLin_mul, ht, Matrix.mulVecLin_zero]
  have hle : LinearMap.range X ≤ LinearMap.ker Y := by
    rintro _ ⟨v,rfl⟩
    exact congrFun (congrArg DFunLike.coe hp) v
  have hX : finrank ℂ (LinearMap.range X) = R := by
    rw [←(LinearEquiv.ofInjective X hinj).finrank_eq]
    simp
  have hY : LinearMap.range Y = ⊤ := LinearMap.range_eq_top.mpr hsur
  have hr := Y.finrank_range_add_finrank_ker
  rw [hY,finrank_top] at hr
  simp only [Module.finrank_pi,Fintype.card_fin] at hr
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [hX]
  omega

#print axioms physicalBlockChart_onto_kernel
end RectangularH3.FiveCorePoles.Cotangent
