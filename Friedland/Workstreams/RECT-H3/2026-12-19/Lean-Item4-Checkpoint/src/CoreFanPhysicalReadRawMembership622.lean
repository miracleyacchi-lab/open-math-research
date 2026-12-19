import CoreFanPhysicalSectionJet617
import CoreFanFlagSymmetry460

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial Filter
open RectangularH3.Projective.MotionLift
open scoped Topology
noncomputable section

def transportedCoefficientRead622 {a b E : ℕ}
    (M : (Fin a × Fin b → ℂ) →ₗ[ℂ] (Fin E → ℂ)) :
    (Fin E → ℂ) →ₗ[ℂ] (Fin a × Fin b → ℂ) :=
  (dotProductEquiv ℂ (Fin a × Fin b)).symm.toLinearMap.comp
    (M.dualMap.comp (dotProductEquiv ℂ (Fin E)).toLinearMap)

set_option maxHeartbeats 500000 in
/-- Keep the entire labelled coefficient predicate when transporting
a raw polynomial section to the physical differentiable chart. -/
theorem physical_read_raw_membership622 {a b c p s k d r E : ℕ} {J : Type*}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (A₁ : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (A₂ : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (ha : IsUnit A₁.det) (hb : IsUnit A₂.det)
    (u : HigherGramExtra565 J c r → ℂ)
    (p : HigherPinnedAmbient571 p s k d r E → Polynomial ℂ)
    (f : Fiber293 a b c → MvPolynomial (Arm293 a b c r ⊕ J) ℂ)
    (U : Finset (Fin r)) (coeff : Fin E → ℂ) (W : Matrix (Fin a × Fin b) Unit (Polynomial ℂ)) :
    let P (t : ℂ) := fun j => (p j).eval t
    let Y (t : ℂ) := higherGramExtension565 e₁ e₂ u (pinnedFrameAction584 A₁ A₂ (P t))
    let G := pairFrameEquiv608 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
      (by rwa [Matrix.det_submatrix_equiv_self]) (by rwa [Matrix.det_submatrix_equiv_self])
    let N (t : ℂ) := (pinnedHigherQuotient583 e₁ e₂ e (P t)).comp G.symm.toLinearMap
    let T (t : ℂ) := transportedCoefficientRead622 (N t)
    IsUnit (((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval (P 0))).det) →
    (atParam W 0).col ()=T 0 coeff →
    (∀ᶠ t in 𝓝 (0:ℂ), (atParam W t).col ()∈actualCoefficient460 Sum.inl f (Y t) U) →
    ∃ (L : ℂ → Fin E → ℂ) (dL : Fin E → ℂ),
      L 0=coeff ∧ (∀ j, HasDerivAt (fun t => L t j) (dL j) 0) ∧
      ∀ᶠ t in 𝓝 (0:ℂ), T t (L t)∈actualCoefficient460 Sum.inl f (Y t) U := by
  classical
  dsimp only
  intro hA hW hGood
  let P (t : ℂ) := fun j => (p j).eval t
  let Y (t : ℂ) := higherGramExtension565 e₁ e₂ u (pinnedFrameAction584 A₁ A₂ (P t))
  let G := pairFrameEquiv608 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
    (by rwa [Matrix.det_submatrix_equiv_self]) (by rwa [Matrix.det_submatrix_equiv_self])
  let N (t : ℂ) := (pinnedHigherQuotient583 e₁ e₂ e (P t)).comp G.symm.toLinearMap
  let T (t : ℂ) := transportedCoefficientRead622 (N t)
  let D := dotProductEquiv ℂ (Fin a × Fin b)
  have hBase : D ((atParam W 0).col ())=(N 0).dualMap (dotProductEquiv ℂ (Fin E) coeff) := by
    rw [hW]
    exact D.apply_symm_apply _
  have hOuter : ∀ᶠ t in 𝓝 (0:ℂ),
      D ((atParam W t).col ())∈(extendedContact308 Sum.inl f (Y t)).dualAnnihilator :=
    hGood.mono fun _ h => h.1
  obtain ⟨hL0,hDeriv,hPull,_⟩ :=
    physical_section_jet617 e₁ e₂ A₁ A₂ ha hb e u p f W (dotProductEquiv ℂ (Fin E) coeff) hA hBase hOuter
  let Q (t : ℂ) := readPhysicalSection617 e₁ e₂ A₁ A₂ e (P t) ((atParam W t).col ())
  let L := fun t => (dotProductEquiv ℂ (Fin E)).symm (Q t)
  have hEval (t : ℂ) (j : Fin E) : L t j=Q t (Pi.single j 1) := rfl
  choose dL hD using hDeriv
  refine ⟨L,dL,?_,fun j => ?_,?_⟩
  · change (dotProductEquiv ℂ (Fin E)).symm (Q 0)=coeff
    rw [show Q 0=dotProductEquiv ℂ (Fin E) coeff from hL0,LinearEquiv.symm_apply_apply]
  · simpa only [hEval] using hD j
  · filter_upwards [hPull,hGood] with t hp' ht
    have hh (w : Fin a × Fin b → ℂ) :
        ((N t).dualMap (Q t)) w=D ((atParam W t).col ()) w := by
      change ((pinnedHigherQuotient583 e₁ e₂ e (P t)).dualMap (Q t)) (G.symm w)=_
      rw [hp']
      change D ((atParam W t).col ()) (G (G.symm w))=_
      rw [G.apply_symm_apply]
    have hEq : T t (L t)=(atParam W t).col () := by
      change D.symm ((N t).dualMap ((dotProductEquiv ℂ (Fin E)) ((dotProductEquiv ℂ (Fin E)).symm (Q t))))=_
      rw [LinearEquiv.apply_symm_apply,LinearMap.ext hh,LinearEquiv.symm_apply_apply]
    exact hEq.symm ▸ ht

#print axioms physical_read_raw_membership622
end
end RectangularH3.FortyEight.SmallWide
