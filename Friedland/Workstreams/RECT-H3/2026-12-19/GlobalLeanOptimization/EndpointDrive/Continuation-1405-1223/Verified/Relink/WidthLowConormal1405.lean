import WidthPairBlock1405
import Mathlib.LinearAlgebra.Matrix.Rank
namespace RectangularH3.WidthStep
open Matrix
open scoped BigOperators

/-- A deficient-column low row has a genuine nonzero conormal.
The retained augmented rank ensures it detects the chosen secured
edge column, not just an abstract cokernel direction. -/
theorem low_conormal_actual1405 {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℂ) (y : I→ℂ)
    (hc : Fintype.card J<Fintype.card I)
    (hAug : Function.Surjective (Matrix.fromCols M (Matrix.of (fun i (_:Unit)=>y i))).mulVec) :
    ∃ q : I→ℂ,Mᵀ.mulVec q=0 ∧ dotProduct q y≠0 := by
  classical
  have hn : ¬ Function.Injective Mᵀ.mulVec := by
    intro h
    have hr : Mᵀ.rank=Fintype.card I := by
      change Module.finrank ℂ (LinearMap.range Mᵀ.mulVecLin)=_
      rw [LinearMap.finrank_range_of_inj h,Module.finrank_fintype_fun_eq_card]
    have hb := Matrix.rank_le_card_height Mᵀ
    omega
  have hn' : ∃ x y, Mᵀ.mulVec x=Mᵀ.mulVec y ∧ x≠y := by
    by_contra! hh
    exact hn (fun x y hxy=>hh x y hxy)
  obtain ⟨x,z,hxz,hne⟩:=hn'
  let q:=x-z
  have hq : Mᵀ.mulVec q=0 := by rw [show q=x-z by rfl,Matrix.mulVec_sub,hxz,sub_self]
  refine ⟨q,hq,?_⟩
  intro hqy
  have h0 : q ᵥ* Matrix.fromCols M (Matrix.of (fun i (_:Unit)=>y i))=0 := by
    funext j
    rcases j with j|⟨⟩
    · have hh := congrFun hq j
      simpa [Matrix.mulVec,Matrix.vecMul,dotProduct,Matrix.transpose_apply,Matrix.fromCols,mul_comm] using hh
    · simpa [Matrix.vecMul,dotProduct,Matrix.fromCols] using hqy
  have h := vecMul_zero_of_surj1140 _ hAug q h0
  exact hne (sub_eq_zero.mp h)

#print axioms low_conormal_actual1405
end RectangularH3.WidthStep
