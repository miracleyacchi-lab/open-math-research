import CoreFanTransportedQuotient608
import CoreFanUpperRawReplay499
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial
noncomputable section
set_option maxHeartbeats 180000 in
theorem actual_selected_pinned_quotient_matches_raw_scratch {a b c r p s k d E : ℕ}
    {I J : Type*} [Fintype I] [DecidableEq I]
    (η : I ⊕ J ≃ Fiber293 a b c)
    (m : Mark293 a b c r) (C : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (A₁ : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (A₂ : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (ha : IsUnit A₁.det) (hb : IsUnit A₂.det)
    (t₀ : HigherGramExtra565 J c r → ℂ) (z₀ : HigherPinnedAmbient571 p s k d r E → ℂ)
    (hA : IsUnit (((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval z₀)).det))
    (hReplay : upperRawPoint447 η m C=
      higherGramExtension565 e₁ e₂ t₀ (pinnedFrameAction584 A₁ A₂ z₀)) :
    let M := pinnedHigherQuotient583 e₁ e₂ e z₀
    let G := pairFrameEquiv608 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
      (by rwa [Matrix.det_submatrix_equiv_self]) (by rwa [Matrix.det_submatrix_equiv_self])
    let N := M.comp G.symm.toLinearMap
    Function.Surjective N ∧ ker N=rawRadialSpan313 (literalMarkPack294 m) := by
  classical
  dsimp only
  obtain ⟨hSurj,hKer,_⟩ := transported_pinned_quotient608 e₁ e₂ A₁ A₂ ha hb e t₀ z₀ hA
  refine ⟨hSurj,?_⟩
  rw [hKer,← hReplay]
  rfl

#print axioms actual_selected_pinned_quotient_matches_raw_scratch
end
end RectangularH3.FortyEight.SmallWide
