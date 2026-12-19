import CoreFanHigherActualJoint377

/-! Retain the literal products while exposing the full quotient to the
physical ambient chart. The same selected prefix makes this quotient onto. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module
open scoped BigOperators

theorem higherLiteralSurj411 {p s k B h E : ℕ} {Q : Type}
    [Fintype Q] [DecidableEq Q] {core : Fin h ↪ Fin p}
    (W : CoreFanBaseWitness199 (B:=B) (E:=E) Q core)
    (S : Fin s → (Fin B → ℂ) →ₗ[ℂ] (Q → ℂ))
    (L : ScalarCoeffs192 ℂ p s k →ₗ[ℂ] (Q → ℂ)) :
    Function.Surjective (fullCoreMap196 L (Sum.elim (fun j => (W.M j).mulVecLin) S)) := by
  apply coreFan_fullMap_onto197
  apply coreFan_extend_onto197 _ _ core
  intro q
  obtain ⟨v,hv⟩ := W.selectedOnto q
  refine ⟨fun i j => v (i,j),?_⟩
  funext t
  have ht := congrFun hv t
  change (∑ ij : Fin h × Fin B, W.M (core ij.1) t ij.2 * v ij) = q t at ht
  rw [Fintype.sum_prod_type] at ht
  simpa only [Finset.sum_apply,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct] using ht

theorem higherLiteralCard411 {U Z Q J : Type}
    [Fintype U] [Fintype Z] [Fintype Q] [Fintype J]
    (A : (U × Z → ℂ) →ₗ[ℂ] (Q → ℂ))
    (v : J → U × Z → ℂ) (hs : Function.Surjective A)
    (hi : LinearIndependent ℂ v) (hk : Submodule.span ℂ (Set.range v) = A.ker) :
    Fintype.card J + Fintype.card Q = Fintype.card U * Fintype.card Z := by
  have hr := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,←hk,finrank_span_eq_card hi] at hr
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_prod] at hr
  omega

#print axioms higherLiteralSurj411
#print axioms higherLiteralCard411
end RectangularH3.FortyEight.SmallWide
