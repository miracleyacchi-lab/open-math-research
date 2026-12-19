import CoreFanSelectedAffineArc
import CoreFanPhysicalSectionJet617
import CoreFanPhysicalReadRawMembership622
import CoreFanSelectedFrozenWidth
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial Filter
open scoped Topology Matrix
noncomputable section
set_option maxHeartbeats 490000 in
theorem actual_selected_affine_width_readback_scratch {a b c p s k d r E w g : ℕ}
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
    IsUnit (((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval (higherPin571 mark sel z))).det) →
    eval (Y 0) ω≠0 →
    ∃ (pZ : HigherPinnedAmbient571 p s k d r E → Polynomial ℂ)
      (dY : Arm293 a b c r ⊕ J → ℂ),
      let Zp (t : ℂ) := Polynomial.eval t ∘ pZ
      let Yp (t : ℂ) := higherGramExtension565 e₁ e₂ aux (pinnedFrameAction584 A₁ A₂ (Zp t))
      let Np (t : ℂ) := (pinnedHigherQuotient583 e₁ e₂ e (Zp t)).comp G.symm.toLinearMap
      let Tp (t : ℂ) := transportedCoefficientRead622 (Np t)
      let Kp (t : ℂ) (o : Finset (Fin r)) := (actualCoefficient460 Sum.inl word (Yp t) o).comap (Tp t)
      (∀ t, Yp t=Y t) ∧ (∀ t, Np t=N t) ∧
      IsUnit (((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval (Zp 0))).det) ∧
      (∀ t, Yp t=Yp 0+t • dY) ∧
      (∀ᶠ t in 𝓝 (0:ℂ), finrank ℂ (Kp t ∅)=w+g ∧ ∀ i, Kp t {sel i}≤Kp t ∅) := by
  classical
  intro Z Y G N hA hω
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
  let T (t : ℂ) := transportedCoefficientRead622 (N t)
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
  exact ⟨pZ,dY,hYp,hNp,hA',hY',hDim'⟩

#print axioms actual_selected_affine_width_readback_scratch
end
end RectangularH3.FortyEight.SmallWide
