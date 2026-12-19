import CoreFanOwnedSectionsTopology629Probe
import CoreFanTransportedQuotient608
import CoreFanSelectedFrozenWidth
import CoreFanHVertFixedArcAtBaseProbe
import CoreFanHVertSelectedBaseProbe
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial Filter RectangularH3.Projective.MotionLift
open scoped Topology
noncomputable section
set_option maxHeartbeats 700000 in
theorem actual_frozen_selected_direct_scratch {a b c r p s k d E w g V : ℕ} {H I J : Type*}
    [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I] [Fintype J]
    (ρ : H ⊕ Fin c ≃ Fin r) (η : I ⊕ J ≃ Fiber293 a b c)
    (m : Mark293 a b c r) (C : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (h : literalJac293 m *ᵥ (fun q => C q.1 q.2)=0)
    (hMax : ∀ n : Mark293 a b c r, (literalJac293 n).rank≤(literalJac293 m).rank)
    (hS : IsUnit ((literalThird343 ρ m).submatrix _root_.id Sum.inr).det)
    (hR : ∀ u : Arm293 a b c r → ℂ,
      ((literalJacPoly294 a b c r).map (eval u)).rank ≤ Fintype.card I)
    (hD : eval (Sum.elim (literalMarkPack294 m) (fun _ : J => 0)) (fanRawPolyDen307 η)≠0)
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (A₁ : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (A₂ : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (ha : IsUnit A₁.det) (hb : IsUnit A₂.det)
    (t₀ : HigherGramExtra565 J c r → ℂ) (z₀ : HigherPinnedAmbient571 p s k d r E → ℂ)
    (hA : IsUnit (((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval z₀)).det))
    (hReplay : upperRawPoint447 η m C=
      higherGramExtension565 e₁ e₂ t₀ (pinnedFrameAction584 A₁ A₂ z₀))
    (hFlag : FrozenFlagOpen613 Sum.inl (fanRawWord307 (r:=r) η) (upperRawPoint447 η m C))
    (hRanks :
      let f := fanRawWord307 (r:=r) η
      let x₀ := upperRawPoint447 η m C
      let A := extendedStack308 Sum.inl f
      ∀ x : Arm293 a b c r ⊕ J → ℂ, (A.map (eval x)).rank≤(A.map (eval x₀)).rank ∧
        ((A.map (eval x)).rank=(A.map (eval x₀)).rank →
          finrank ℂ (extendedContact308 Sum.inl f x)≤finrank ℂ (extendedContact308 Sum.inl f x₀))) :
    let D := fun i => Fin (finrank ℂ (seedPairSpace343 m (ρ i)))
    let B : (i : H ⊕ Fin c) → D i → Fin a × Fin b → ℂ :=
      fun i j => (Module.finBasis ℂ (seedPairSpace343 m (ρ i)) j).val
    let f := fanRawWord307 (r:=r) η
    let x₀ := upperRawPoint447 η m C
    let A := (extendedStack308 Sum.inl f).map (eval x₀)
    let Y₀ := higherGramExtension565 e₁ e₂ t₀ (pinnedFrameAction584 A₁ A₂ z₀)
    let M₀ := pinnedHigherQuotient583 e₁ e₂ e z₀
    let G₀ := pairFrameEquiv608 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
      (by rwa [Matrix.det_submatrix_equiv_self]) (by rwa [Matrix.det_submatrix_equiv_self])
    let M := M₀.comp G₀.symm.toLinearMap
    let X := stackContact302.map (eval (literalMarkPack294 m))
    let Z := (extendedContact308 Sum.inl f x₀).dualAnnihilator
    let Γ := normalizedSeedGale341 (literalThird343 ρ m)
    ∀ seed : Matrix ((i : H ⊕ Fin c) × D i) Unit ℂ, pairValues B seed=C*literalThird343 ρ m →
    let U := WordVelocity133 B Γ seed
    let dA := (actualBorderDerivative550 B Sum.inr ρ.symm ((literalThird343 ρ m).submatrix _root_.id Sum.inr)
      (literalPairMatrix362 m)).comp (wordColumnLinear552.comp U.subtype)

    let T := actualQuotientRead618 M
    ∀ (Q : Z →ₗ[ℂ] Module.Dual ℂ (Fin r × Row302 a b c → ℂ)),
      (∀ z v, Q z (A *ᵥ v)=z.val (X *ᵥ v)) →
    ∀ (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r)
      (G : Fin k → Matrix (Fin (d+1)) (Fin (d+1)) ℂ)
      (F₀ : Matrix (Fin E) (Fin (w+g)) ℂ)
      (B₀ : Fin k → Matrix (Fin (w+g)) (Fin g) ℂ)
      (L₀ : Matrix (Fin (w+g)) (Fin E) ℂ) (π : Matrix (Fin V) (Fin E) ℂ),
      HigherPinned571 mark sel z₀ → L₀*F₀=1 → π*F₀=0 →
    ∀ (ω : MvPolynomial (Arm293 a b c r ⊕ J) ℂ),
      eval x₀ ω≠0 →
      (∀ y : Arm293 a b c r ⊕ J → ℂ, eval y ω≠0 →
        let R := rawRadialSpan313 (y ∘ Sum.inl)
        let S := extendedContact308 Sum.inl f y
        finrank ℂ (actualCoefficient460 Sum.inl f y ∅)=w+g ∧
        ∀ i : Fin r, finrank ℂ (range ((S.map R.mkQ).mkQ.comp
          ((rawPairTangent313 (y ∘ Sum.inl) i).map R.mkQ).subtype))=w) →
      range (T.comp F₀.mulVecLin)=actualCoefficient460 Sum.inl f x₀ ∅ →
      (∀ i, range ((T.comp F₀.mulVecLin).comp (B₀ i).mulVecLin)
        =actualCoefficient460 Sum.inl f x₀ {sel i}) →
      ∀ (u : U), ∃ (dF : Matrix (Fin E) (Fin (w+g)) ℂ) (dH : Fin k → Matrix (Fin E) (Fin g) ℂ),
        (∀ i (z : Z), M.dualMap (dotProductEquiv ℂ (Fin E) (F₀.col i))=z.val →
          ∀ v ∈ ker A.mulVecLin, dotProductEquiv ℂ (Fin E) (dF.col i) (M (X *ᵥ v))=Q z (dA u *ᵥ v)) ∧
        (∀ i, π*dH i=(π*dF)*B₀ i) ∧
        ∀ (cell : PhysicalMixedCell387 mark s (d+1)) j,
          pinnedHigherArcCells583 mark e z₀ G cell ⬝ᵥ (dH (higherCellOwner574 cell)).col j=0 := by
  classical
  dsimp only
  intro seed hs Q hQ mark sel G F₀ B₀ L₀ π hz hL hπ ω hω hWidth hOuter hInner u
  let Y₀ := higherGramExtension565 e₁ e₂ t₀ (pinnedFrameAction584 A₁ A₂ z₀)
  let G₀ := pairFrameEquiv608 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
    (by rwa [Matrix.det_submatrix_equiv_self]) (by rwa [Matrix.det_submatrix_equiv_self])
  let M := (pinnedHigherQuotient583 e₁ e₂ e z₀).comp G₀.symm.toLinearMap
  let f := fanRawWord307 (r:=r) η
  let x₀ := upperRawPoint447 η m C
  let A := (extendedStack308 Sum.inl f).map (eval x₀)
  let X := stackContact302.map (eval (literalMarkPack294 m))
  let Z := (extendedContact308 Sum.inl f x₀).dualAnnihilator
  let D := fun i => Fin (finrank ℂ (seedPairSpace343 m (ρ i)))
  let B : (i : H ⊕ Fin c) → D i → Fin a × Fin b → ℂ :=
    fun i j => (Module.finBasis ℂ (seedPairSpace343 m (ρ i)) j).val
  let U := WordVelocity133 B (normalizedSeedGale341 (literalThird343 ρ m)) seed
  let dA := (actualBorderDerivative550 B Sum.inr ρ.symm ((literalThird343 ρ m).submatrix _root_.id Sum.inr)
      (literalPairMatrix362 m)).comp (wordColumnLinear552.comp U.subtype)
  have hp := transported_pinned_quotient608 e₁ e₂ A₁ A₂ ha hb e t₀ z₀ hA
  have hPack : Y₀ ∘ Sum.inl=literalMarkPack294 m :=
    congrArg (fun y : Arm293 a b c r ⊕ J → ℂ => y ∘ Sum.inl) hReplay.symm
  have hMR : ker M=rawRadialSpan313 (literalMarkPack294 m) := by
    have hh : ker M=rawRadialSpan313 (Y₀ ∘ Sum.inl) := hp.2.1
    rwa [hPack] at hh
  obtain ⟨x,hx,hC,hPairs,hSections⟩ := same_gram_owned_physical_sections_topology_scratch
    ρ η m C h hMax hS hR hD M hp.1 hMR hFlag hRanks seed hs Q hQ u
  have hDim := fixed_gram_same_width_matrix_jets_scratch m f ω x M sel hC
    (by rwa [hx]) hp.1 hMR hPairs hWidth
  have hOuter₀ (i : Fin (w+g)) : actualQuotientRead618 M (F₀.col i)∈actualCoefficient460 Sum.inl f (x 0) ∅ := by
    rw [hx,←hOuter]
    refine ⟨Pi.single i 1,?_⟩
    rw [comp_apply,Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
  have hInner₀ (i : Fin k) (j : Fin g) :
      actualQuotientRead618 M ((F₀*B₀ i).col j)∈actualCoefficient460 Sum.inl f (x 0) {sel i} := by
    rw [hx,←hInner i]
    refine ⟨Pi.single j 1,?_⟩
    rw [comp_apply,comp_apply,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec,Matrix.mulVec_single_one]
  let R (z : Z) (dl : Module.Dual ℂ (Fin E → ℂ)) :=
    ∀ v ∈ ker A.mulVecLin, dl (M (X *ᵥ v))=Q z (dA u *ᵥ v)
  have hArc (z : Z) (l : Module.Dual ℂ (Fin E → ℂ)) (hMl : M.dualMap l=z.val)
      (o : Option (Fin r)) (ho : ∀ i, o=some i → fixedPairMatrix364 m i *ᵥ
          ((dotProductEquiv ℂ (Fin a × Fin b)).symm (M.dualMap l))=0) :=
    hSections z l hMl o (by rw [← hMl]; exact ho)
  obtain ⟨F,H,dF,dH,_,_,_,hDH,hMem,hRes,hRel⟩ :=
    actual_fixed_arc_nested_at_base_scratch m x x₀ hx f M hPairs sel F₀ B₀ L₀ π hL hπ R
      (hDim.mono (fun t ht => ⟨ht.1,fun i => (ht.2 i).1⟩)) hOuter₀ hInner₀ hArc
  refine ⟨dF,dH,hRes,hRel,?_⟩
  exact actual_frozen_raw_gauge_owner_jet_scratch e₁ e₂ e A₁ A₂ ha hb mark sel z₀ hz hA
    t₀ m x (hx.trans hReplay) hPairs f H dH hDH G (hMem.mono (fun t ht => ht.2))

#print axioms actual_frozen_selected_direct_scratch
end
end RectangularH3.FortyEight.SmallWide
