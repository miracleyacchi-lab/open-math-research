import CoreFanWeightedCanonicalGauge430
import CoreFanSubsetContact461

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial
noncomputable section
variable {a b c r : ℕ} {σ : Type*}

theorem fan_weighted_image_prefix_match434
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (z : σ → ℂ) (U : Finset (Fin r)) :
    let R := rawRadialSpan313 (z ∘ e)
    (⨆ i : U, range ((fanWeightedLocalImage430 (z ∘ e) i.val).domRestrict
      (ker ((extendedBorder308 e f i.val).map (eval z)).mulVecLin))) =
      (filteredContactSpace461 (fun p => C (eval z (f p))) (z ∘ e) U).map R.mkQ := by
  dsimp only
  unfold filteredContactSpace461
  rw [Submodule.map_sup,show (rawRadialSpan313 (z ∘ e)).map
    (rawRadialSpan313 (z ∘ e)).mkQ = ⊥ by simp, sup_bot_eq,Submodule.map_iSup]
  congr 1
  funext i
  rw [extendedBorder_eval308]
  change range (((rawRadialSpan313 (z ∘ e)).mkQ.comp
    ((contactImagePoly300 i.val).map (eval (z ∘ e))).mulVecLin).comp
      (ker ((literalBorder300 i.val (fun p => C (eval z (f p)))).map (eval (z ∘ e))).mulVecLin).subtype) = _
  rw [LinearMap.comp_assoc,LinearMap.range_comp,LinearMap.range_comp,Submodule.range_subtype]

#print axioms fan_weighted_image_prefix_match434
end
end RectangularH3.FortyEight.SmallWide
