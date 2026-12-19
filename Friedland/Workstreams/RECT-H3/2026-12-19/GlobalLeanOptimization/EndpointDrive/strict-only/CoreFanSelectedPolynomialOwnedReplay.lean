import CoreFanSelectedRealOwnedMatrix
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial Filter
open scoped Topology Matrix
noncomputable section
set_option maxHeartbeats 240000 in
theorem actual_polynomial_owned_replay_scratch {a b c p s k d r E w g D : ℕ}
    {J : Type*}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (A₁ : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (A₂ : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (ha : IsUnit A₁.det) (hb : IsUnit A₂.det)
    (sel : Fin k ↪ Fin r)
    (aux : HigherGramExtra565 J c r → ℂ)
    (word : Fiber293 a b c → MvPolynomial (Arm293 a b c r ⊕ J) ℂ)
    (pZ : HigherPinnedAmbient571 p s k d r E → Polynomial ℂ)
    (dY : Arm293 a b c r ⊕ J → ℂ)
    (Y : ℂ → Arm293 a b c r ⊕ J → ℂ)
    (N : ℂ → (Fin a × Fin b → ℂ) →ₗ[ℂ] (Fin E → ℂ))
    (Z₀ : Matrix (Fin E) (Fin (w+g)) ℂ) (B : Fin k → Matrix (Fin (w+g)) (Fin g) ℂ)
    (L₀ : Matrix (Fin (w+g)) (Fin E) ℂ) (π : Matrix (Fin D) (Fin E) ℂ)
    (hL : L₀*Z₀=1) (hπ : π*Z₀=0) :
    let G := pairFrameEquiv608 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
      (by rwa [Matrix.det_submatrix_equiv_self]) (by rwa [Matrix.det_submatrix_equiv_self])
    let Zp (t : ℂ) := Polynomial.eval t ∘ pZ
    let Yp (t : ℂ) := higherGramExtension565 e₁ e₂ aux (pinnedFrameAction584 A₁ A₂ (Zp t))
    let Np (t : ℂ) := (pinnedHigherQuotient583 e₁ e₂ e (Zp t)).comp G.symm.toLinearMap
    let T (t : ℂ) := transportedCoefficientRead622 (N t)
    let Tp (t : ℂ) := transportedCoefficientRead622 (Np t)
    let Kp (t : ℂ) (o : Finset (Fin r)) := (actualCoefficient460 Sum.inl word (Yp t) o).comap (Tp t)
    (∀ t, Yp t=Y t) →
    (∀ t, Np t=N t) →
    IsUnit (((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval (Zp 0))).det) →
    (∀ t, Yp t=Yp 0+t • dY) →
    (∀ᶠ t in 𝓝 (0:ℂ), finrank ℂ (Kp t ∅)=w+g ∧ ∀ i, Kp t {sel i}≤Kp t ∅) →
    AffineOwnedOpen619 Sum.inl word (Y 0) →
    range ((T 0).comp Z₀.mulVecLin)=actualCoefficient460 Sum.inl word (Y 0) ∅ →
    (∀ i, range (((T 0).comp Z₀.mulVecLin).comp (B i).mulVecLin)
      =actualCoefficient460 Sum.inl word (Y 0) {sel i}) →
    ∃ (dF : Matrix (Fin E) (Fin (w+g)) ℂ)
      (H : Fin k → ℂ → Matrix (Fin E) (Fin g) ℂ)
      (dH : Fin k → Matrix (Fin E) (Fin g) ℂ),
      (∀ i, H i 0=Z₀*B i) ∧
      (∀ i q j, HasDerivAt (fun t => H i t q j) (dH i q j) 0) ∧
      (∀ᶠ t in 𝓝 (0:ℂ), ∀ i j, T t ((H i t).col j)∈actualCoefficient460 Sum.inl word (Y t) {sel i}) ∧
      ∀ i, π*dH i=(π*dF)*B i := by
  classical
  intro G Zp Yp Np T Tp Kp hYp hNp hA' hY' hDim' hO hR hB
  have eY (t : ℂ) : Yp t=Y t := hYp t
  have eN (t : ℂ) : Np t=N t := hNp t
  have hO' : AffineOwnedOpen619 Sum.inl word (Yp 0) :=
    Eq.mpr (congrArg (AffineOwnedOpen619 Sum.inl word) (eY 0)) hO
  have hR' : range ((Tp 0).comp Z₀.mulVecLin)=actualCoefficient460 Sum.inl word (Yp 0) ∅ := by
    change range ((transportedCoefficientRead622 (Np 0)).comp Z₀.mulVecLin)=_
    rw [eY 0,eN 0]; exact hR
  have hB' (i : Fin k) : range (((Tp 0).comp Z₀.mulVecLin).comp (B i).mulVecLin)
      =actualCoefficient460 Sum.inl word (Yp 0) {sel i} := by
    change range (((transportedCoefficientRead622 (Np 0)).comp Z₀.mulVecLin).comp (B i).mulVecLin)=_
    rw [eY 0,eN 0]; exact hB i
  obtain ⟨F,H,dF,dH,_,hH,_,hDH,hMem,hRel⟩ :=
    actual_affine_owned_matrix_jets_scratch e₁ e₂ e A₁ A₂ ha hb aux pZ
      word dY sel Z₀ B L₀ π hL hπ hA' hY' hO' hR' hB' hDim'
  refine ⟨dF,H,dH,hH,hDH,?_,hRel⟩
  filter_upwards [hMem] with t ht i j
  have hj : Tp t ((H i t).col j)∈actualCoefficient460 Sum.inl word (Yp t) {sel i} := ht.2 i j
  change transportedCoefficientRead622 (Np t) ((H i t).col j)∈_ at hj
  rwa [eN t,eY t] at hj

#print axioms actual_polynomial_owned_replay_scratch
end
end RectangularH3.FortyEight.SmallWide
