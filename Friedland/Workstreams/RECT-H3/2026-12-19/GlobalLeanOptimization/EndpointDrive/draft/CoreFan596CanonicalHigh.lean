import CoreFan596SameSelectedPoint
import CoreFanSelectedWidthGuard
import CoreFanCanonicalHighPhysicalAxes
import CoreFanSelected614AffineInputs
import CoreFanHigherCanonicalJointSeed614
import CoreFanDefectGramPivot
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial Filter RectangularH3.Contact RectangularH3.Projective.MotionLift
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000 in
theorem coreFan_canonical_high_from_actual_614_scratch {a b c q : ℕ} {H I J : Type}
    [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I] [Fintype J]
    (s : Strict a b c)
    (ha : 13≤a) (ha' : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (he : 3*b<deficit a b c)
    (hq : (q:ℤ)=⌈(deficit a b c:ℝ)/L a b+max 0 ((L a b:ℝ)/((c:ℝ)-L a b)-1)⌉)
    (hh : (deficit a b c+(b-(q+2))-1)/(b-(q+2))=q+1)
    (ρ : H ⊕ Fin c ≃ Fin (expected a b c)) (η : I ⊕ J ≃ Fiber293 a b c)
    (hc₂ : L a b+2≤c) (hr : 0<expected a b c)
    (hDefect : ¬ ComplexSpan a b c (expected a b c))
    (hD : fanRawPolyDen307 (r:=expected a b c) η≠0)
    (hR : ∀ u : Arm293 a b c (expected a b c) → ℂ,
      ((literalJacPoly294 a b c (expected a b c)).map (eval u)).rank≤Fintype.card I)
    (hSeed : ∃ u : Arm293 a b c (expected a b c) → ℂ,
      Function.Injective (((literalJacPoly294 a b c (expected a b c)).map (eval u)).submatrix
        _root_.id (η ∘ Sum.inl)).mulVec) :
    ∃ w g : ℕ, (0<w → w<L a b → 0<g → b-(q+2)<L a b-w →
      CoreFanChargedObstruction206 a b c) ∧
    Generic (fun x : Arm293 a b c (expected a b c) ⊕ J → ℂ =>
      let f := fanRawWord307 (r:=expected a b c) η
      let R := rawRadialSpan313 (x ∘ Sum.inl)
      let S := extendedContact308 Sum.inl f x
      finrank ℂ (actualCoefficient460 Sum.inl f x ∅)=w+g ∧
      ∀ i : Fin (expected a b c), finrank ℂ (range ((S.map R.mkQ).mkQ.comp
        ((rawPairTangent313 (x ∘ Sum.inl) i).map R.mkQ).subtype))=w) := by
  classical
  let r := expected a b c
  let E := deficit a b c
  let p := 2*q+1
  let k := q+2
  let f := fanRawWord307 (r:=r) η
  obtain ⟨w,g,hGram⟩ := generic_same_gram_motion_charge_with_width_guard_scratch
    ρ η (by omega) (by omega) hr hc₂ hDefect hD hR hSeed
  refine ⟨w,g,?_,?_⟩
  · intro hw hwL hg hHigh
    have hRaw := hGram.and ((frozen_flag_open_generic613 Sum.inl f).and (affine_owned_open619 Sum.inl f))
    obtain ⟨d,hd,mark,hPos,hMark,hSelect⟩ :=
      higher_canonical_joint_seed614 s ha ha' hb hc he hq _ hRaw hh
    subst mark
    obtain ⟨e₁,e₂,e,F,P,hP,κ,⟨I₀⟩⟩ := canonical_high_physical_axes_scratch s ha ha' hb hc he hq hh hd
    have hShape := fan_actual_higher_shape350 s ha ha' hb hc he hq hh
    have hq₈ : q≤8 := hShape.2.1
    have hcr : c≤r := by
      simpa only [Fintype.card_fin] using
        Fintype.card_le_of_injective (fun i : Fin c => ρ (.inr i))
          (fun i j hij => Sum.inr.inj (ρ.injective hij))
    let sel : Fin (q+2) ↪ Fin r := Fin.castLEEmb (by unfold L at hc₂; omega)
    obtain ⟨aux,A₁,A₂,z,ha₀,hb₀,hChosen,hA,hPdet,dj,hDJ,hSurj,_⟩ :=
      hSelect e₁ e₂ sel e F P hP I₀
    let mark := higherMark369 hPos (higherCanonicalRows355 q) (higherMarkedIndex377 q)
    let z₀ := higherPin571 mark sel z
    let Y₀ := higherGramExtension565 e₁ e₂ aux (pinnedFrameAction584 A₁ A₂ z₀)
    let m := literalMarkOf294 (Y₀ ∘ Sum.inl)
    let C := slices293 (fun p => eval Y₀ (f p))
    obtain ⟨⟨hReplay,hDim,⟨ω,hω,hWidth⟩,hC,hMax,hS,hDen,hRanks,seed,hSeed₀,Q,dZ,hQ,hRead,d',hFactor,hCharge⟩,hFlag,hO⟩ := hChosen
    have hOn : Function.Surjective dj := by
      intro u
      let I₁ := (LinearEquiv.sumPiEquivProdPi ℂ _ _ (fun _ => ℂ)).trans
              ((LinearEquiv.refl ℂ (_ → ℂ)).prodCongr I₀.symm)
      obtain ⟨v,hv⟩ := hSurj (I₁ u)
      exact ⟨v,I₁.injective hv⟩
    obtain ⟨R,hJ,hPriv,hScal,hGraph⟩ := actual_614_affine_geometry_inputs_scratch hPos
      (higherCanonicalRows355 q) (higherMarkedIndex377 q) sel e F P hP I₀ z dj hDJ hOn
      (isUnit_iff_ne_zero.mpr hA) (fun i => isUnit_iff_ne_zero.mpr (hPdet i))
    exact high_chart_596_on_actual_614_point ρ η m C hC hMax hS hR hDen e₁ e₂ e A₁ A₂ ha₀ hb₀ aux z₀
      (isUnit_iff_ne_zero.mpr hA) hReplay (by rwa [hReplay]) hRanks s ha ha' hb hc he hq hh
      rfl rfl rfl rfl rfl hd hw hwL hg hHigh mark sel z rfl (F ∘ higherMarkedIndex377 q)
      (P ∘ higherMarkedIndex377 q) R hJ hPriv hScal hGraph (by rwa [hReplay])
      seed hSeed₀ Q hQ dZ hRead d' hFactor (by rw [hDim]; exact hCharge) ω (by rwa [hReplay]) hWidth
  · apply hGram.mono
    intro x hx
    obtain ⟨ω,hω,hWidth⟩ := hx.2.2.1
    exact hWidth x hω

set_option maxHeartbeats 270000 in
theorem coreFan_canonical_high_branch_596_closed_scratch {a b c q : ℕ}
    (s : Strict a b c) (ha : 13≤a) (ha' : a≤24) (hb : 600≤b)
    (hc : 2*L a b≤c+5) (he : 3*b<deficit a b c)
    (hq : (q:ℤ)=⌈(deficit a b c:ℝ)/L a b+max 0 ((L a b:ℝ)/((c:ℝ)-L a b)-1)⌉)
    (hh : (deficit a b c+(b-(q+2))-1)/(b-(q+2))=q+1)
    (hDefect : ¬ ComplexSpan a b c (expected a b c)) :
    ∃ (i : ℕ) (J : Type) (_ : Fintype J) (η : Fin i ⊕ J ≃ Fiber293 a b c) (w g : ℕ),
      (0<w → w<L a b → 0<g → b-(q+2)<L a b-w → CoreFanChargedObstruction206 a b c) ∧
      Generic (fun x : Arm293 a b c (expected a b c) ⊕ J → ℂ =>
        let f := fanRawWord307 (r:=expected a b c) η
        let R := rawRadialSpan313 (x ∘ Sum.inl)
        let S := extendedContact308 Sum.inl f x
        finrank ℂ (actualCoefficient460 Sum.inl f x ∅)=w+g ∧
        ∀ j : Fin (expected a b c), finrank ℂ (range ((S.map R.mkQ).mkQ.comp
          ((rawPairTangent313 (x ∘ Sum.inl) j).map R.mkQ).subtype))=w) := by
  classical
  have hc₂ : L a b+2≤c := by unfold L at *; omega
  let r := expected a b c
  have hCnt := (critical_complement_room520 s (by omega : L a b<c)
    (w:=0) (g:=0) (H:=deficit a b c) (by simp)).1
  change c+1≤r at hCnt
  let ρ : Fin (r-c) ⊕ Fin c ≃ Fin r := Fintype.equivOfCardEq (by simp; omega)
  obtain ⟨i,J,_,η,hD,hR,hSeed⟩ := actual_defect_gram_pivot_scratch hDefect
  obtain ⟨w,g,hCharge,hOpen⟩ := coreFan_canonical_high_from_actual_614_scratch s ha ha' hb hc he hq hh
    ρ η hc₂ (by omega : 0<r) hDefect hD hR hSeed
  exact ⟨i,J,inferInstance,η,w,g,hCharge,hOpen⟩

#print axioms coreFan_canonical_high_branch_596_closed_scratch
end
end RectangularH3.FortyEight.SmallWide
