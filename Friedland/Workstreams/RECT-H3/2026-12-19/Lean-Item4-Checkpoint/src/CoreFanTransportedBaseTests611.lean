import CoreFanTransportedQuotient608
import CoreFanActualNestedBaseFrames609
import CoreFanPinnedQuotientIncidence575

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial
noncomputable section

/-- The literal singleton condition gives precisely the owner's
pair annihilator, without dropping the equality constraints at a
shared cell. -/
theorem singleton_actual_pair_ann611 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (word : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ) (i : Fin r) (v : Fin a × Fin b → ℂ)
    (hv : v∈actualCoefficient460 inc word x {i}) :
    dotProductEquiv ℂ (Fin a × Fin b) v∈
      (range (literalPairMatrix362 (literalMarkOf294 (x ∘ inc)) i).mulVecLin).dualAnnihilator := by
  classical
  have hV := (Submodule.mem_iInf _).mp hv.2 ⟨i,Finset.mem_singleton_self i⟩
  have hV' : fixedPairMatrix364 (literalMarkOf294 (x ∘ inc)) i *ᵥ v=0 := mem_ker.mp hV
  apply (Submodule.mem_dualAnnihilator _).mpr
  rintro u ⟨w,rfl⟩
  let A := literalPairMatrix362 (literalMarkOf294 (x ∘ inc)) i
  change v ⬝ᵥ (A *ᵥ w)=0
  rw [← Matrix.dotProduct_transpose_mulVec A w v,show A.transpose *ᵥ v=0 from hV',dotProduct_zero]

/-- The covectors chosen in the transformed original singleton each
annihilate their exact physical columns on the common pinned base. -/
theorem transported_base_test_zero611 {a b c p s k d r E : ℕ} {J : Type*}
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
    (cell : PhysicalMixedCell387 mark s (d+1)) (l : Module.Dual ℂ (Fin E → ℂ)) :
    let y := higherGramExtension565 e₁ e₂ t (pinnedFrameAction584 A₁ A₂ z)
    let M := pinnedHigherQuotient583 e₁ e₂ e z
    let G := pairFrameEquiv608 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
      (by rwa [Matrix.det_submatrix_equiv_self]) (by rwa [Matrix.det_submatrix_equiv_self])
    let N := M.comp G.symm.toLinearMap
    let T := fanQuotientTail348 ((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval z))⁻¹
    (dotProductEquiv ℂ (Fin a × Fin b)).symm (N.dualMap l) ∈
        actualCoefficient460 Sum.inl word y {sel (higherCellOwner574 cell)} →
    l (T.col (e.symm (higherOwnedCell574 mark cell)))=0 := by
  classical
  dsimp only
  intro hl
  let y := higherGramExtension565 e₁ e₂ t (pinnedFrameAction584 A₁ A₂ z)
  let M := pinnedHigherQuotient583 e₁ e₂ e z
  let G := pairFrameEquiv608 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
    (by rwa [Matrix.det_submatrix_equiv_self]) (by rwa [Matrix.det_submatrix_equiv_self])
  let N := M.comp G.symm.toLinearMap
  have h := singleton_actual_pair_ann611 Sum.inl word y (sel (higherCellOwner574 cell))
    ((dotProductEquiv ℂ (Fin a × Fin b)).symm (N.dualMap l)) hl
  rw [LinearEquiv.apply_symm_apply] at h
  have hp := pinned_frame_pullback_pair585 e₁ e₂ A₁ A₂ t z
    (sel (higherCellOwner574 cell)) (N.dualMap l) h
  have hG : pairFrameAction585 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)=G.toLinearMap := rfl
  rw [hG] at hp
  have hN : N.comp G.toLinearMap=M := (transported_pinned_quotient608 e₁ e₂ A₁ A₂ ha hb e t z hA).2.2
  have he : (N.dualMap l).comp G.toLinearMap=M.dualMap l := by
    apply LinearMap.ext
    intro v
    exact congrArg l (LinearMap.congr_fun hN v)
  rw [he] at hp
  exact pinned_quotient_incidence575 e₁ e₂ e mark sel t z hz cell l hp

#print axioms transported_base_test_zero611
end
end RectangularH3.FortyEight.SmallWide
