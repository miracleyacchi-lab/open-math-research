import CoreFanFrozenSelectedDirect
import CoreFanActualSelectedAffineJets
import CoreFanFixedBaseHReal
import CoreFanHVertResidualProbe
import CoreFanSelectedRecordJets
import CoreFanSelectedVerticalRead
import CoreFanSelectedPrivateDenom
import CoreFanPhysicalFrame615Probe
import CoreFanCanonicalHighCost601
import CoreFan596Terminal
import CoreFanSelectedPinnedQuotient
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial Filter RectangularH3.Projective.MotionLift
open scoped Topology
noncomputable section
set_option maxHeartbeats 700000 in
theorem high_chart_596_on_actual_614_point {a b c r p s k d E w g q : ℕ} {H I J : Type*}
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

    (hs : Strict a b c)
    (ha₀ : 13≤a) (ha₁ : a≤24) (hb₀ : 600≤b) (hc₀ : 2*L a b≤c+5)
    (he₀ : 3*b<deficit a b c)
    (hq : (q:ℤ)=⌈(deficit a b c:ℝ)/L a b+max 0 ((L a b:ℝ)/((c:ℝ)-L a b)-1)⌉)
    (hh : (deficit a b c+(b-(q+2))-1)/(b-(q+2))=q+1)
    (hp : p=2*q+1) (hs₀ : s=a-(2*q+1)) (hk₀ : k=q+2)
    (hr₀ : r=expected a b c) (hE₀ : E=deficit a b c)
    (hd : d+1=b-(q+2)) (hw : 0<w) (hwL : w<L a b) (hg : 0<g)
    (hHigh : b-(q+2)<L a b-w)
    (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r)
    (z : HigherPinnedAmbient571 p s k d r E → ℂ)
    (hz₀ : z₀=higherPin571 mark sel z)
    (F : FanPrivate344 (Fin k) (Fin E) (Fin (d+1)))
    (P : Fin k → Matrix (Fin (d+1)) (Fin E) ℂ) :
    let f := fanRawWord307 (r:=r) η
    let x₀ := upperRawPoint447 η m C
    let A := (extendedStack308 Sum.inl f).map (eval x₀)
    let X := stackContact302.map (eval (literalMarkPack294 m))
    let Z := (extendedContact308 Sum.inl f x₀).dualAnnihilator
    let W := (rawRadialSpan313 (literalMarkPack294 m)).dualAnnihilator
    let S := Z.comap W.subtype
    let j := S.mapQ Z W.subtype le_rfl
    let D := fun i => Fin (finrank ℂ (seedPairSpace343 m (ρ i)))
    let B : (i : H ⊕ Fin c) → D i → Fin a × Fin b → ℂ :=
      fun i j => (Module.finBasis ℂ (seedPairSpace343 m (ρ i)) j).val
    let Γ := normalizedSeedGale341 (literalThird343 ρ m)
    let σ := HigherPinnedAmbient571 p s k d r E
    let V (v : σ → ℂ) := pinnedPrivateCurve624 mark e (fun t => higherPin571 mark sel (z+t • v))
    let Scal (v : σ → ℂ) := pinnedScalarCurve624 mark e (fun t => higherPin571 mark sel (z+t • v))
    let V₀ := pinnedPrivateCurve624 mark e (fun _ => z₀) 0
    let F₀ := higherPrivateNormalize579 V₀ P
    ∀ (R : (σ → ℂ) →ₗ[ℂ] (((ReserveNonmark192 mark s × Fin E) → ℂ) × range (fanPrivateProject344 F₀ P))),
    Function.Surjective R →
    (∀ v, ∀ᶠ t in 𝓝 (0:ℂ), ∀ i, IsUnit (P i*V v t i).det) →
    (∀ v i, HasDerivAt (fun t => Scal v t i) ((R v).1 i) 0) →
    (∀ v i o j, HasDerivAt (fun t => (higherPhysicalGraph431 F (V v t) P).val i o j)
      ((R v).2.val i o j) 0) →
    AffineOwnedOpen619 Sum.inl f x₀ →
    ∀ seed : Matrix ((i : H ⊕ Fin c) × D i) Unit ℂ, pairValues B seed=C*literalThird343 ρ m →
    let U := WordVelocity133 B Γ seed
    let dA := (actualBorderDerivative550 B Sum.inr ρ.symm ((literalThird343 ρ m).submatrix _root_.id Sum.inr)
      (literalPairMatrix362 m)).comp (wordColumnLinear552.comp U.subtype)
    ∀ (Q : Z →ₗ[ℂ] Module.Dual ℂ (Fin r × Row302 a b c → ℂ)),
    (∀ z v, Q z (A *ᵥ v)=z.val (X *ᵥ v)) →
    ∀ (dZ : U →ₗ[ℂ] (Z →ₗ[ℂ] (Module.Dual ℂ (Fin a × Fin b → ℂ) ⧸ Z))),
    (∀ u z (z' : Module.Dual ℂ (Fin a × Fin b → ℂ)),
      (∀ v ∈ ker A.mulVecLin, z' (X *ᵥ v)=Q z (dA u *ᵥ v)) → dZ u z=Z.mkQ z') →
    ∀ (d' : U →ₗ[ℂ] (Z →ₗ[ℂ] W ⧸ S)), (∀ u z, j (d' u z)=dZ u z) →
    (1+r*w≤finrank ℂ (range d')+c*finrank ℂ Z) →
    ∀ ω : MvPolynomial (Arm293 a b c r ⊕ J) ℂ,
      eval x₀ ω≠0 →
      (∀ y : Arm293 a b c r ⊕ J → ℂ, eval y ω≠0 →
        let R := rawRadialSpan313 (y ∘ Sum.inl)
        let S := extendedContact308 Sum.inl f y
        finrank ℂ (actualCoefficient460 Sum.inl f y ∅)=w+g ∧
        ∀ i : Fin r, finrank ℂ (range ((S.map R.mkQ).mkQ.comp
          ((rawPairTangent313 (y ∘ Sum.inl) i).map R.mkQ).subtype))=w) →
      CoreFanChargedObstruction206 a b c := by
  classical
  subst p s k r E z₀
  dsimp only
  intro R hJ hPriv hScal hGraph hO seed hSeed Q hQ dZ hRead d' hFactor hCharge ω hω hWidth
  let f := fanRawWord307 η
  let x₀ := upperRawPoint447 η m C
  let Z := (extendedContact308 Sum.inl f x₀).dualAnnihilator
  let W := (rawRadialSpan313 (literalMarkPack294 m)).dualAnnihilator
  let z₀ := higherPin571 mark sel z
  let G := pairFrameEquiv608 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
    (by rwa [Matrix.det_submatrix_equiv_self]) (by rwa [Matrix.det_submatrix_equiv_self])
  let M := (pinnedHigherQuotient583 e₁ e₂ e z₀).comp G.symm.toLinearMap
  let Y₀ := higherGramExtension565 e₁ e₂ t₀ (pinnedFrameAction584 A₁ A₂ z₀)
  let V₀ := pinnedPrivateCurve624 mark e (fun _ => z₀) 0
  let G₀ := fun i => (P i*V₀ i)⁻¹
  have hz := higher_pin_selected571 mark sel z
  have hWidth₀ : eval Y₀ ω≠0 := hReplay ▸ hω
  obtain ⟨hDim₀,hWidths₀⟩ := hWidth Y₀ hWidth₀
  obtain ⟨F₁,B₁,hF,hRange,hEach,hRaw⟩ := physical_nested_base615 e₁ e₂ A₁ A₂ ha hb e mark sel t₀ z₀
    hz hA f hDim₀ hWidths₀
  obtain ⟨hSurj,hKer⟩ := actual_selected_pinned_quotient_matches_raw_scratch η m C e₁ e₂ e
    A₁ A₂ ha hb t₀ z₀ hA hReplay
  have hPack : x₀ ∘ Sum.inl=literalMarkPack294 m := rfl
  have hRad : rawRadialSpan313 (literalMarkPack294 m) ≤ extendedContact308 Sum.inl f x₀ := by
    rw [← hPack]
    exact fan_actual_contact_contains_radial320 Sum.inl f x₀
  have hZW : Z≤W := Submodule.dualAnnihilator_anti hRad
  have hH : w+g≤deficit a b c := by
    have hn := LinearMap.finrank_le_finrank_of_injective hF
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using hn
  have hW : W=(ker M).dualAnnihilator := congrArg Submodule.dualAnnihilator hKer.symm
  let A := (extendedStack308 Sum.inl f).map (eval x₀)
  let X := stackContact302.map (eval (literalMarkPack294 m))
  let D := fun i => Fin (finrank ℂ (seedPairSpace343 m (ρ i)))
  let B : (i : H ⊕ Fin c) → D i → Fin a × Fin b → ℂ :=
    fun i j => (Module.finBasis ℂ (seedPairSpace343 m (ρ i)) j).val
  let U := WordVelocity133 B (normalizedSeedGale341 (literalThird343 ρ m)) seed
  let dA := (actualBorderDerivative550 B Sum.inr ρ.symm ((literalThird343 ρ m).submatrix _root_.id Sum.inr)
      (literalPairMatrix362 m)).comp (wordColumnLinear552.comp U.subtype)
  obtain ⟨qM,hqM,hBack⟩ := canonical_matrix_vertical_readback_scratch A X dA M hSurj W hW Z Q dZ hRead d' hFactor
  let eM := qM.symm.trans (dotProductEquiv ℂ (Fin (deficit a b c))).symm
  have hRange' : range ((actualQuotientRead618 M).comp F₁.mulVecLin)=actualCoefficient460 Sum.inl f x₀ ∅ := by
    rw [hReplay]
    exact hRange
  have hEach' (i) : range (((actualQuotientRead618 M).comp F₁.mulVecLin).comp (B₁ i).mulVecLin) =
      actualCoefficient460 Sum.inl f x₀ {sel i} := by
    rw [hReplay]
    exact (hEach i).2
  obtain ⟨eZ,eQ,V,L₀,π,dM,hQ₀,hEZ,hL,hπ,_,_,hSplit,hRank,hChart⟩ :=
    physical_outer_chart_scratch hH W Z hZW eM F₁ hF
      (physical_outer_frame_range_scratch Sum.inl f x₀ M W qM hqM F₁ hRange') d'
  have hCardInner : Fintype.card (Fin (w+g)) = Fintype.card (Fin g) + Fintype.card (Fin w) := by
    simp only [Fintype.card_fin]
    omega
  have hInner' (i : Fin (q+2)) := matrix_frame_complement594 (B₁ i) (hEach i).1 hCardInner
  choose K T J₀ hR₀ _ _ _ hSplitB using hInner'
  let cells := Function.Embedding.refl (PhysicalMixedCell387 mark (a-(2*q+1)) (d+1))
  let base := pinnedHigherArcCells583 mark e z₀ G₀
  have hBase := pinned_arc_owned_zero_scratch mark e z₀ G₀ (fun i => F₁*B₁ i) hRaw
  obtain ⟨hCard,hk,hFee⟩ := canonical_high_cell_cost601 hs ha₀ ha₁ hb₀ hc₀ he₀ hq hh hd hwL hHigh mark
  have hPin (v) : ∀ᶠ t in 𝓝 (0:ℂ), HigherPinned571 mark sel (higherPin571 mark sel (z+t • v)) :=
    Filter.Eventually.of_forall (fun _ => higher_pin_selected571 mark sel _)
  have hZero (v) : higherPin571 mark sel (z+(0:ℂ) • v)=z₀ := by simp only [z₀,zero_smul,add_zero]
  have hReal := actual_hReal_selected_base_from_matrix_jets_scratch e₁ e₂ e A₁ A₂ ha hb mark sel t₀
    (fun v t => higherPin571 mark sel (z+t • v)) z₀ hZero f F P F₁ B₁ π R hPriv hScal hGraph hPin
    (by
      intro v
      apply actual_selected_affine_jets_scratch e₁ e₂ e A₁ A₂ ha hb mark sel t₀ z v f ω F₁ B₁ L₀ π hL hπ hWidth hA
      · simpa only [hZero v] using hWidth₀
      · simpa only [hZero v,←hReplay] using hO
      · simpa only [hZero v,←hReplay] using hRange'
      · simpa only [hZero v,←hReplay] using hEach')
  have hVertRaw := actual_frozen_selected_direct_scratch ρ η m C h hMax hS hR hD e₁ e₂ e A₁ A₂ ha hb
    t₀ z₀ hA hReplay hFlag hRanks seed hSeed Q hQ mark sel G₀ F₁ B₁ L₀ π hz hL hπ ω hω hWidth hRange' hEach'
  let Residual (u : U) (z : Z) (dl : Module.Dual ℂ (Fin (deficit a b c) → ℂ)) :=
    ∀ v ∈ ker A.mulVecLin, dl (M (X *ᵥ v))=Q z (dA u *ᵥ v)
  have hVert := actual_outer_residual_to_owned_column_classes_scratch M W Z hZW qM hqM F₁ hF eZ
    π B₁ higherCellOwner574 base hEZ d' Residual hBack hVertRaw
  exact high_chart_actual_column_terminal_scratch hw hwL hg hH hk hCard hFee mark _ P R hJ cells
    higherCellOwner574 base F₁ V L₀ π B₁ K T J₀ hSplit hSplitB hL hR₀ hBase dM W Z eM hF eZ eQ hQ₀
    d' hRank hCharge hChart hReal hVert

#print axioms high_chart_596_on_actual_614_point
end
end RectangularH3.FortyEight.SmallWide
