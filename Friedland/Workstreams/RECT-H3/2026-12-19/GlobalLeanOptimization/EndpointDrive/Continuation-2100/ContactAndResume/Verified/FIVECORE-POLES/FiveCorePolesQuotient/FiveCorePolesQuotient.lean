import FiveCorePolesModularRank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Lean.Elab.Tactic.Omega

namespace RectangularH3.FiveCorePoles
open Matrix Module

abbrev overC {I J : Type*} (A : Matrix I J ℤ) : Matrix I J ℂ := A.map (Int.castRingHom ℂ)

/-- The checked free-coordinate block is a nonzero scalar identity. Its
right inverse, supported on those actual original coordinates, proves
surjectivity of the original quotient matrix. -/
theorem quotient_onto_of_free {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (F : Matrix J I ℤ) (free : J → I)
    (d : ℤ) (hd : (d : ZMod 1009) ≠ 0)
    (hf : F.submatrix id free = d • (1 : Matrix J J ℤ)) :
    Function.Surjective (overC F).mulVec := by
  have hd' : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (fun h => hd (by simp [h]))
  let K : Matrix I J ℂ := fun i j => if i = free j then (d : ℂ)⁻¹ else 0
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
  refine ⟨K,?_⟩
  ext i j
  have hh : F i (free j) = d * (1 : Matrix J J ℤ) i j := congrFun (congrFun hf i) j
  have hentry : overC F i (free j) = (d : ℂ) * (1 : Matrix J J ℂ) i j := by
    change (F i (free j) : ℂ) = _
    rw [hh, Int.cast_mul]
    by_cases h : i=j <;> simp [Matrix.one_apply,h]
  rw [Matrix.mul_apply]
  simp [K, mul_ite, Matrix.one_apply]
  change overC F i (free j) * (d : ℂ)⁻¹ = _
  rw [hentry]
  by_cases h : i = j <;> simp [Matrix.one_apply,h,hd']

/-- The actual checked radial columns are all of the quotient kernel, not
just some vectors vanishing in the candidate quotient. -/
theorem quotient_exact_of_checked_radial {I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N] [DecidableEq I] [DecidableEq J]
    (A : Matrix I N ℤ) (F : Matrix J N ℤ)
    (hA : Function.Injective (overC Aᵀ).mulVec)
    (hF : Function.Surjective (overC F).mulVec)
    (hzero : A * Fᵀ = 0) (hsize : Fintype.card I + Fintype.card J = Fintype.card N) :
    LinearMap.range (overC Aᵀ).mulVecLin = LinearMap.ker (overC F).mulVecLin := by
  let X := (overC Aᵀ).mulVecLin
  let Y := (overC F).mulVecLin
  have hp : Y.comp X = 0 := by
    have ht : F * Aᵀ = 0 := by simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_zero] using congrArg Matrix.transpose hzero
    have hz : overC F * overC Aᵀ = 0 := by
      rw [overC,overC,←Matrix.map_mul,ht,Matrix.map_zero]
      exact (Int.castRingHom ℂ).map_zero
    change (overC F).mulVecLin.comp (overC Aᵀ).mulVecLin = 0
    rw [←Matrix.mulVecLin_mul,hz,Matrix.mulVecLin_zero]
  have hle : LinearMap.range X ≤ LinearMap.ker Y := by
    rintro _ ⟨v,rfl⟩
    exact congrFun (congrArg DFunLike.coe hp) v
  have hX : finrank ℂ (LinearMap.range X) = Fintype.card I := by
    rw [←(LinearEquiv.ofInjective X hA).finrank_eq]
    simp
  have hY : LinearMap.range Y = ⊤ := LinearMap.range_eq_top.mpr hF
  have hr := Y.finrank_range_add_finrank_ker
  rw [hY,finrank_top] at hr
  simp only [Module.finrank_pi] at hr
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [hX]
  omega

#print axioms quotient_onto_of_free
#print axioms quotient_exact_of_checked_radial
end RectangularH3.FiveCorePoles
