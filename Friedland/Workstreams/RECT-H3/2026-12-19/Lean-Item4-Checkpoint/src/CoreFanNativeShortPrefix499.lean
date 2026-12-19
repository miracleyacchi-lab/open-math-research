import CoreFanWeightedActualPrefixes439
import CoreFanActualNativeOmission491
import CoreFanFlagSymmetry460

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
open scoped BigOperators
noncomputable section
variable {a b c r : ℕ} {σ : Type*}

theorem actual_prefix_common_form499
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ) (U : Finset (Fin r))
    (hn : actualCoefficient460 e f x U ≠ ⊥) :
    ∃ G : Module.Dual ℂ (Fin a × Fin b → ℂ), G ≠ 0 ∧
      G ∈ (extendedContact308 e f x).dualAnnihilator ∧
      ∀ i : U, G ∈ (range ((extendedPair308 e i.val).map (eval x)).mulVecLin).dualAnnihilator := by
  obtain ⟨v,hv,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  rw [actualCoefficient460,Submodule.mem_inf,Submodule.mem_iInf] at hv
  let d := dotProductEquiv ℂ (Fin a × Fin b)
  refine ⟨d v,fun h => h0 (d.injective (h.trans d.map_zero.symm)),hv.1,?_⟩
  intro i
  apply (Submodule.mem_dualAnnihilator _).mpr
  rintro _ ⟨q,rfl⟩
  have hp : literalMarkPack294 (literalMarkOf294 (x ∘ e)) = x ∘ e := by
    funext ⟨j,u⟩
    rcases u with u | (u|u) <;> rfl
  have he : ((extendedPair308 e i.val).map (eval x)).transpose =
      fixedPairMatrix364 (literalMarkOf294 (x ∘ e)) i.val := by
    rw [extendedPair_eval308,fixedPairMatrix364,hp]
  have hh := LinearMap.mem_ker.mp (hv.2 i)
  change _ *ᵥ v = 0 at hh
  change v ⬝ᵥ (((extendedPair308 e i.val).map (eval x)) *ᵥ q) = 0
  rw [← dotProduct_transpose_mulVec,he,hh,dotProduct_zero]

theorem actual_native_prefix_read499
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ) (U : Finset (Fin r)) :
    let R := rawRadialSpan313 (x ∘ e)
    let S := extendedContact308 e f x
    let m := literalMarkOf294 (x ∘ e)
    let T := slices293 (fun p => eval x (f p))
    let B := actualContactPlane449 m T S R
    let Q (i : U) := range ((fanWeightedLocalImage430 (x ∘ e) i.val).domRestrict
      (ker ((extendedBorder308 e f i.val).map (eval x)).mulVecLin))
    (∀ i : U, finrank ℂ (B i.val) = finrank ℂ (Q i)) ∧
    finrank ℂ ↥(⨆ i : U, B i.val) =
      finrank ℂ ↥((filteredContactSpace461 (fun p => C (eval x (f p))) (x ∘ e) U).map R.mkQ) := by
  dsimp only
  let R := rawRadialSpan313 (x ∘ e)
  let S := extendedContact308 e f x
  let V := S.map R.mkQ
  let m := literalMarkOf294 (x ∘ e)
  let T := slices293 (fun p => eval x (f p))
  let B := actualContactPlane449 m T S R
  let Q (i : U) := range ((fanWeightedLocalImage430 (x ∘ e) i.val).domRestrict
    (ker ((extendedBorder308 e f i.val).map (eval x)).mulVecLin))
  have hC (i : Fin r) : (B i).map V.subtype = actualLocalQuotContact473 e f x i := by
    unfold B actualContactPlane449
    rw [← actual_label_contact_eq490 e f x i]
    change ((actualLocalQuotContact473 e f x i).comap V.subtype).map V.subtype = _
    rw [Submodule.map_comap_subtype,inf_eq_right.mpr
      ((le_iSup (actualLocalQuotContact473 e f x) i).trans (actual_native_contact_sum491 e f x).le)]
  have hQ (i : U) : Q i = actualLocalQuotContact473 e f x i.val := by
    unfold Q actualLocalQuotContact473
    change range ((R.mkQ.comp ((contactImagePoly300 i.val).map (eval (x ∘ e))).mulVecLin).comp
      (ker ((extendedBorder308 e f i.val).map (eval x)).mulVecLin).subtype) = _
    rw [LinearMap.comp_assoc,LinearMap.range_comp,LinearMap.range_comp,Submodule.range_subtype]
  refine ⟨fun i => ?_,?_⟩
  · change finrank ℂ (B i.val) = finrank ℂ (Q i)
    rw [hQ i,← hC i.val]
    exact (Submodule.equivMapOfInjective V.subtype V.subtype_injective (B i.val)).finrank_eq
  · rw [← fan_weighted_image_prefix_match434 e f x U]
    have hm : (⨆ i : U, B i.val).map V.subtype = ⨆ i : U, Q i := by
      rw [Submodule.map_iSup]
      exact iSup_congr fun i => (hC i.val).trans (hQ i).symm
    rw [← hm]
    exact (Submodule.equivMapOfInjective V.subtype V.subtype_injective _).finrank_eq

#print axioms actual_prefix_common_form499
#print axioms actual_native_prefix_read499
end
end RectangularH3.FortyEight.SmallWide
