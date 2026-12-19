import CoreFanAssembleNestedJets620
import CoreFanAffineRawLabelled619
import CoreFanPhysicalReadRawMembership622
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 200000 in
theorem actual_affine_owned_physical_column_scratch {a b c p s k d r E : ℕ} {J : Type*}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (A₁ : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (A₂ : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (ha : IsUnit A₁.det) (hb : IsUnit A₂.det)
    (u : HigherGramExtra565 J c r → ℂ)
    (p : HigherPinnedAmbient571 p s k d r E → Polynomial ℂ)
    (f : Fiber293 a b c → MvPolynomial (Arm293 a b c r ⊕ J) ℂ)
    (o : Option (Fin r)) (coeff : Fin E → ℂ) (v : Arm293 a b c r ⊕ J → ℂ) :
    let P (t : ℂ) := fun j => (p j).eval t
    let Y (t : ℂ) := higherGramExtension565 e₁ e₂ u (pinnedFrameAction584 A₁ A₂ (P t))
    let G := pairFrameEquiv608 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
      (by rwa [Matrix.det_submatrix_equiv_self]) (by rwa [Matrix.det_submatrix_equiv_self])
    let N (t : ℂ) := (pinnedHigherQuotient583 e₁ e₂ e (P t)).comp G.symm.toLinearMap
    let T (t : ℂ) := transportedCoefficientRead622 (N t)
    IsUnit (((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval (P 0))).det) →
    (∀ t, Y t=Y 0+t • v) →
    AffineOwnedOpen619 Sum.inl f (Y 0) →
    T 0 coeff∈actualCoefficient460 Sum.inl f (Y 0) (ownerLabelSet619 o) →
    ∃ (L : ℂ → Fin E → ℂ) (dL : Fin E → ℂ),
      L 0=coeff ∧ (∀ j, HasDerivAt (fun t => L t j) (dL j) 0) ∧
      ∀ᶠ t in 𝓝 (0:ℂ), T t (L t)∈actualCoefficient460 Sum.inl f (Y t) (ownerLabelSet619 o) := by
  classical
  dsimp only
  intro hA hAff hOpen hInit
  obtain ⟨W,hW,hGood⟩ := affine_owned_raw_polynomial619 Sum.inl f _ v hAff hOpen o _ hInit
  exact physical_read_raw_membership622 e₁ e₂ e A₁ A₂ ha hb u p f (ownerLabelSet619 o) coeff W hA hW hGood

#print axioms actual_affine_owned_physical_column_scratch

set_option maxHeartbeats 240000 in
theorem actual_affine_owned_matrix_jets_scratch {a b c p s k d r E w g D : ℕ} {J : Type*}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (A₁ : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (A₂ : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (ha : IsUnit A₁.det) (hb : IsUnit A₂.det)
    (aux : HigherGramExtra565 J c r → ℂ)
    (pZ : HigherPinnedAmbient571 p s k d r E → Polynomial ℂ)
    (word : Fiber293 a b c → MvPolynomial (Arm293 a b c r ⊕ J) ℂ)
    (dx : Arm293 a b c r ⊕ J → ℂ)
    (sel : Fin k → Fin r)
    (Z₀ : Matrix (Fin E) (Fin (w+g)) ℂ) (B : Fin k → Matrix (Fin (w+g)) (Fin g) ℂ)
    (L₀ : Matrix (Fin (w+g)) (Fin E) ℂ) (π : Matrix (Fin D) (Fin E) ℂ)
    (hL : L₀*Z₀=1) (hπ : π*Z₀=0) :
    let Z (t : ℂ) := fun i => (pZ i).eval t
    let Y (t : ℂ) := higherGramExtension565 e₁ e₂ aux (pinnedFrameAction584 A₁ A₂ (Z t))
    let G := pairFrameEquiv608 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
      (by rwa [Matrix.det_submatrix_equiv_self]) (by rwa [Matrix.det_submatrix_equiv_self])
    let N (t : ℂ) := (pinnedHigherQuotient583 e₁ e₂ e (Z t)).comp G.symm.toLinearMap
    let T (t : ℂ) := transportedCoefficientRead622 (N t)
    let K (t : ℂ) (U : Finset (Fin r)) := (actualCoefficient460 Sum.inl word (Y t) U).comap (T t)
    IsUnit (((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval (Z 0))).det) →
    (∀ t, Y t=Y 0+t • dx) →
    AffineOwnedOpen619 Sum.inl word (Y 0) →
    (range ((T 0).comp Z₀.mulVecLin)=actualCoefficient460 Sum.inl word (Y 0) ∅) →
    (∀ i, range (((T 0).comp Z₀.mulVecLin).comp (B i).mulVecLin)
      =actualCoefficient460 Sum.inl word (Y 0) {sel i}) →
    (∀ᶠ t in 𝓝 (0:ℂ), finrank ℂ (K t ∅)=w+g ∧ ∀ i, K t {sel i}≤K t ∅) →
    ∃ (F : ℂ → Matrix (Fin E) (Fin (w+g)) ℂ)
      (H : Fin k → ℂ → Matrix (Fin E) (Fin g) ℂ)
      (dF : Matrix (Fin E) (Fin (w+g)) ℂ) (dH : Fin k → Matrix (Fin E) (Fin g) ℂ),
      F 0=Z₀ ∧ (∀ i, H i 0=Z₀*B i) ∧
      (∀ q j, HasDerivAt (fun t => F t q j) (dF q j) 0) ∧
      (∀ i q j, HasDerivAt (fun t => H i t q j) (dH i q j) 0) ∧
      (∀ᶠ t in 𝓝 (0:ℂ), range (F t).mulVecLin=K t ∅ ∧ ∀ i j, (H i t).col j∈K t {sel i}) ∧
      ∀ i, π*dH i=(π*dF)*B i := by
  classical
  dsimp only
  intro hA hAff hOpen hBase hEach hDim
  refine assemble_nested_matrix_jets620 _ _ Z₀ B L₀ π hL hπ
    (by simpa only [Fintype.card_fin] using hDim) ?_ ?_
  · intro j
    refine actual_affine_owned_physical_column_scratch e₁ e₂ e A₁ A₂ ha hb aux pZ
      word none (Z₀.col j) dx hA hAff hOpen ?_
    simp only [ownerLabelSet619,Option.elim_none]
    rw [← hBase]
    refine ⟨Pi.single j 1,?_⟩
    rw [LinearMap.comp_apply,Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
  · intro i j
    refine actual_affine_owned_physical_column_scratch e₁ e₂ e A₁ A₂ ha hb aux pZ
      word (some (sel i)) ((Z₀*B i).col j) dx hA hAff hOpen ?_
    simp only [ownerLabelSet619,Option.elim_some]
    rw [← hEach i]
    refine ⟨Pi.single j 1,?_⟩
    rw [LinearMap.comp_apply,LinearMap.comp_apply,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec,Matrix.mulVec_single_one]

#print axioms actual_affine_owned_matrix_jets_scratch
end
end RectangularH3.FortyEight.SmallWide
