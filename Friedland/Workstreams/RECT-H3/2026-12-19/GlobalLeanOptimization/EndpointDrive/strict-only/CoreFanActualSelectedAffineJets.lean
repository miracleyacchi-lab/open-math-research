import CoreFanSelectedAffineArc
import CoreFanSelectedRealOwnedMatrix
import CoreFanSelectedFrozenWidth
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial Filter
open scoped Topology Matrix
noncomputable section
set_option maxHeartbeats 490000 in
theorem actual_selected_affine_jets_scratch {a b c p s k d r E w g D : ℕ}
    {J : Type*} [Fintype J]
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (A₁ : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (A₂ : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (ha : IsUnit A₁.det) (hb : IsUnit A₂.det)
    (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r)
    (aux : HigherGramExtra565 J c r → ℂ)
    (z v : HigherPinnedAmbient571 p s k d r E → ℂ)
    (word : Fiber293 a b c → MvPolynomial (Arm293 a b c r ⊕ J) ℂ)
    (ω : MvPolynomial (Arm293 a b c r ⊕ J) ℂ)
    (Z₀ : Matrix (Fin E) (Fin (w+g)) ℂ) (B : Fin k → Matrix (Fin (w+g)) (Fin g) ℂ)
    (L₀ : Matrix (Fin (w+g)) (Fin E) ℂ) (π : Matrix (Fin D) (Fin E) ℂ)
    (hL : L₀*Z₀=1) (hπ : π*Z₀=0)
    (hWidth : ∀ y : Arm293 a b c r ⊕ J → ℂ, eval y ω≠0 →
      let R := rawRadialSpan313 (y ∘ Sum.inl)
      let S := extendedContact308 Sum.inl word y
      finrank ℂ (actualCoefficient460 Sum.inl word y ∅)=w+g ∧
      ∀ i : Fin r, finrank ℂ (range ((S.map R.mkQ).mkQ.comp
        ((rawPairTangent313 (y ∘ Sum.inl) i).map R.mkQ).subtype))=w) :
    let Z (t : ℂ) := higherPin571 mark sel (z+t • v)
    let Y (t : ℂ) := higherGramExtension565 e₁ e₂ aux (pinnedFrameAction584 A₁ A₂ (Z t))
    let G := pairFrameEquiv608 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
      (by rwa [Matrix.det_submatrix_equiv_self]) (by rwa [Matrix.det_submatrix_equiv_self])
    let N (t : ℂ) := (pinnedHigherQuotient583 e₁ e₂ e (Z t)).comp G.symm.toLinearMap
    let T (t : ℂ) := transportedCoefficientRead622 (N t)
    IsUnit (((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval (higherPin571 mark sel z))).det) →
    eval (Y 0) ω≠0 →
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
  intro Z Y G N T hA hω hO hR hB
  obtain ⟨⟨pZ,hpZ⟩,⟨dY,hY⟩,_,hCY,_,hQuot⟩ :=
    pinned_affine_one_record_scratch e₁ e₂ A₁ A₂ ha hb e mark sel aux z v hA
  have hP : (fun (t : ℂ) i => (pZ i).eval t) = Z :=
    funext fun t => funext (hpZ t)
  have hDim := same_principal_width_matrix_jets_scratch Sum.inl word ω Y N sel hCY hω
    (hQuot.mono (fun t ht => ⟨ht.2.1,ht.2.2⟩)) hWidth
  let Zp (t : ℂ) : HigherPinnedAmbient571 p s k d r E → ℂ := Polynomial.eval t ∘ pZ
  have hPZ (t : ℂ) : Zp t=Z t := congrFun hP t
  let Yp (t : ℂ) := higherGramExtension565 e₁ e₂ aux (pinnedFrameAction584 A₁ A₂ (Zp t))
  let Np (t : ℂ) := (pinnedHigherQuotient583 e₁ e₂ e (Zp t)).comp G.symm.toLinearMap
  have hYp (t : ℂ) : Yp t=Y t :=
    congrArg (fun Zt => higherGramExtension565 e₁ e₂ aux (pinnedFrameAction584 A₁ A₂ Zt)) (hPZ t)
  have hNp (t : ℂ) : Np t=N t :=
    congrArg (fun Zt => (pinnedHigherQuotient583 e₁ e₂ e Zt).comp G.symm.toLinearMap) (hPZ t)
  let Tp (t : ℂ) := transportedCoefficientRead622 (Np t)
  let K (t : ℂ) (o : Finset (Fin r)) := (actualCoefficient460 Sum.inl word (Yp t) o).comap (Tp t)
  let K' (t : ℂ) (o : Finset (Fin r)) := (actualCoefficient460 Sum.inl word (Y t) o).comap (T t)
  have hK (t : ℂ) (o : Finset (Fin r)) : K t o=K' t o :=
    congrArg₂ (fun y n => (actualCoefficient460 Sum.inl word y o).comap (transportedCoefficientRead622 n))
      (hYp t) (hNp t)
  have hDim' : ∀ᶠ t in 𝓝 (0:ℂ), finrank ℂ (K t ∅)=w+g ∧ ∀ i, K t {sel i}≤K t ∅ := by
    filter_upwards [hDim] with t ht
    constructor
    · rw [hK t ∅]
      exact ht.1
    · intro i
      rw [hK t {sel i},hK t ∅]
      exact (ht.2 i).1
  have hA' : IsUnit (((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval (Zp 0))).det) := by
    rw [hPZ 0]
    simpa only [Z,zero_smul,add_zero] using hA
  have hY' (t : ℂ) : Yp t=Yp 0+t • dY := by rw [hYp t,hYp 0]; exact hY t
  have hO' : AffineOwnedOpen619 Sum.inl word (Yp 0) := hYp 0 ▸ hO
  have hR' : range ((Tp 0).comp Z₀.mulVecLin)=actualCoefficient460 Sum.inl word (Yp 0) ∅ := by
    change range ((transportedCoefficientRead622 (Np 0)).comp Z₀.mulVecLin)=_
    rw [hYp 0,hNp 0]; exact hR
  have hB' (i : Fin k) : range (((Tp 0).comp Z₀.mulVecLin).comp (B i).mulVecLin)
      =actualCoefficient460 Sum.inl word (Yp 0) {sel i} := by
    change range (((transportedCoefficientRead622 (Np 0)).comp Z₀.mulVecLin).comp (B i).mulVecLin)=_
    rw [hYp 0,hNp 0]; exact hB i
  obtain ⟨F,H,dF,dH,_,hH,_,hDH,hMem,hRel⟩ :=
    actual_affine_owned_matrix_jets_scratch e₁ e₂ e A₁ A₂ ha hb aux pZ
      word dY sel Z₀ B L₀ π hL hπ hA' hY' hO' hR' hB' hDim'
  refine ⟨dF,H,dH,hH,hDH,?_,hRel⟩
  filter_upwards [hMem] with t ht i j
  have hj : Tp t ((H i t).col j)∈actualCoefficient460 Sum.inl word (Yp t) {sel i} := ht.2 i j
  change transportedCoefficientRead622 (Np t) ((H i t).col j)∈_ at hj
  rwa [hNp t,hYp t] at hj

#print axioms actual_selected_affine_jets_scratch
end
end RectangularH3.FortyEight.SmallWide
