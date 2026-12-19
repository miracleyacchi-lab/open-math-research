import CoreFanTransportedBaseTests611

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial
noncomputable section

set_option maxHeartbeats 600000 in
/-- Choose the full base of a single high-contact comparison on the
actual physical quotient. The outer frame and every owner's inner
frame represent the true coefficient spaces of the transformed Gram
configuration; the tests are surjective and kill the exact base cells. -/
theorem physical_nested_base615 {a b c p s k d r E w g : ℕ} {J : Type*}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (A₁ : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (A₂ : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (ha : IsUnit A₁.det) (hb : IsUnit A₂.det)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r)
    (t : HigherGramExtra565 J c r → ℂ) (z : HigherPinnedAmbient571 p s k d r E → ℂ)
    (hz : HigherPinned571 mark sel z)
    (hA : IsUnit (((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval z)).det))
    (word : Fiber293 a b c → MvPolynomial (Arm293 a b c r ⊕ J) ℂ)
    (hDim : let y := higherGramExtension565 e₁ e₂ t (pinnedFrameAction584 A₁ A₂ z)
      finrank ℂ (actualCoefficient460 Sum.inl word y ∅)=w+g)
    (hWidth :
      let y := higherGramExtension565 e₁ e₂ t (pinnedFrameAction584 A₁ A₂ z)
      let R := rawRadialSpan313 (y ∘ Sum.inl)
      let S := extendedContact308 Sum.inl word y
      ∀ i : Fin r, finrank ℂ (range ((S.map R.mkQ).mkQ.comp
        ((rawPairTangent313 (y ∘ Sum.inl) i).map R.mkQ).subtype))=w) :
    let y := higherGramExtension565 e₁ e₂ t (pinnedFrameAction584 A₁ A₂ z)
    let M := pinnedHigherQuotient583 e₁ e₂ e z
    let G := pairFrameEquiv608 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
      (by rwa [Matrix.det_submatrix_equiv_self]) (by rwa [Matrix.det_submatrix_equiv_self])
    let N := M.comp G.symm.toLinearMap
    let tr := (dotProductEquiv ℂ (Fin a × Fin b)).symm.toLinearMap.comp
      (N.dualMap.comp (dotProductEquiv ℂ (Fin E)).toLinearMap)
    let T := fanQuotientTail348 ((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval z))⁻¹
    ∃ (Z : Matrix (Fin E) (Fin (w+g)) ℂ)
      (B : Fin k → Matrix (Fin (w+g)) (Fin g) ℂ),
      Function.Injective Z.mulVecLin ∧
      range (tr.comp Z.mulVecLin)=actualCoefficient460 Sum.inl word y ∅ ∧
      (∀ i, Function.Injective (B i).mulVecLin ∧
        range ((tr.comp Z.mulVecLin).comp (B i).mulVecLin)=actualCoefficient460 Sum.inl word y {sel i}) ∧
      ∀ cell : PhysicalMixedCell387 mark s (d+1), ∀ j : Fin g,
        T.col (e.symm (higherOwnedCell574 mark cell)) ⬝ᵥ (Z*B (higherCellOwner574 cell)).col j=0 := by
  classical
  dsimp only
  let y := higherGramExtension565 e₁ e₂ t (pinnedFrameAction584 A₁ A₂ z)
  let M := pinnedHigherQuotient583 e₁ e₂ e z
  let G := pairFrameEquiv608 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
    (by rwa [Matrix.det_submatrix_equiv_self]) (by rwa [Matrix.det_submatrix_equiv_self])
  let N := M.comp G.symm.toLinearMap
  let tr := (dotProductEquiv ℂ (Fin a × Fin b)).symm.toLinearMap.comp
    (N.dualMap.comp (dotProductEquiv ℂ (Fin E)).toLinearMap)
  obtain ⟨hs,hker,_⟩ := transported_pinned_quotient608 e₁ e₂ A₁ A₂ ha hb e t z hA
  obtain ⟨Z,B',hZ,hRange,hEach⟩ := actual_nested_base_frames609 Sum.inl word y N hs hker hDim hWidth
  let B := fun i : Fin k => B' (sel i)
  refine ⟨Z,B,hZ,hRange,fun i => hEach (sel i),?_⟩
  intro cell j
  let i := higherCellOwner574 cell
  let l := dotProductEquiv ℂ (Fin E) ((Z*B i).col j)
  have hmem : tr ((Z*B i).col j)∈actualCoefficient460 Sum.inl word y {sel i} := by
    rw [← (hEach (sel i)).2]
    exact ⟨Pi.single j 1,by
      change tr (Z *ᵥ (B i *ᵥ Pi.single j 1))=tr ((Z*B i).col j)
      rw [Matrix.mulVec_mulVec,Matrix.mulVec_single_one]⟩
  have hh := transported_base_test_zero611 e₁ e₂ A₁ A₂ ha hb e mark sel t z hz hA word cell l hmem
  rw [dotProduct_comm]
  exact hh

#print axioms physical_nested_base615
end
end RectangularH3.FortyEight.SmallWide
