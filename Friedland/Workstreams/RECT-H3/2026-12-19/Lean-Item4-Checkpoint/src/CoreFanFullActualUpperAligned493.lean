import CoreFanFlagSymmetry460
import CoreFanUpperWordSections447
import CoreFanChosenUpperColumns445
import CoreFanActualUpperVelocity425
import CoreFanPrescribedTangencyArc427
import CoreFanFullUpperTangent431
import CoreFanMixedFullRadical379

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Contact
open RectangularH3.Projective.MotionLift
noncomputable section

set_option maxHeartbeats 950000 in
/-- The full-support upper comparison on the original generic physical
Gram incidence. All moving curves and sections needed for the upper
bound are constructed. The input labelled spaces specify the exact
old/enlarged kernels and contact images; no rank or derivative of a
moving contact space is assumed. -/
theorem full_actual_contact_upper_aligned493 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c)
    (hR : ∀ u : Arm293 a b c r → ℂ,
      ((literalJacPoly294 a b c r).map (eval u)).rank ≤ Fintype.card I)
    (hSeed : ∃ u : Arm293 a b c r → ℂ,
      Function.Injective (((literalJacPoly294 a b c r).map (eval u)).submatrix _root_.id
        (s ∘ Sum.inl)).mulVec) :
    ∃ d, ∃ F : Matrix (Fin d) (Fin a × Fin b) (MvPolynomial (Arm293 a b c r ⊕ J) ℂ),
      ∃ g : MvPolynomial (Arm293 a b c r ⊕ J) ℂ, g≠0 ∧
      ∀ (m : Mark293 a b c r) (T : Matrix (Fin a × Fin b) (Fin c) ℂ),
        T.rank=c →
        (∀ n : Mark293 a b c r, (literalJac293 n).rank≤(literalJac293 m).rank) →
        literalJac293 m *ᵥ (fun p => T p.1 p.2)=0 →
        (∀ i, 2≤finrank ℂ (ker (fixedPairMatrix364 m i*T).mulVecLin)) →
        let x₀ := upperRawPoint447 s m T
        eval x₀ g≠0 →
        eval (Sum.elim (literalMarkPack294 m) (fun _ : J => 0)) (fanRawPolyDen307 s)≠0 →
        let S := extendedContact308 Sum.inl (fanRawWord307 s) x₀
        let Z := ker (F.map (eval x₀)).mulVecLin
        let R := rawRadialSpan313 (literalMarkPack294 m)
        Z = actualCoefficient460 Sum.inl (fanRawWord307 s) x₀ ∅ ∧
        ∀ (A : Fin r → Submodule ℂ (range T.mulVecLin))
          (C : Fin r → Submodule ℂ Z)
          (B : Fin r → Submodule ℂ (S.map R.mkQ)),
          (∀ i, T.mulVecLin.rangeRestrict (m.z i)∈A i) →
          (∀ i (y : Fin a × Fin b → ℂ),
            y∈contactImage132 (literalBorderFirst365 m T i) (literalBorderHess365 m T i)
              (literalPairMatrix362 m i).mulVecLin →
            ∃ hy : y∈S, (⟨R.mkQ y,Submodule.mem_map_of_mem hy⟩ : S.map R.mkQ)∈B i) →
          (∀ i (z : C i), fixedPairMatrix364 m i *ᵥ (z:Z).val=0) →
          (∀ i (y : B i), ∃ (η : PairArm300 a b → ℂ)
            (hy : literalPairMatrix362 m i *ᵥ η∈S),
            mixedActualRadical374 m T i η ∧
            (⟨R.mkQ (literalPairMatrix362 m i *ᵥ η),Submodule.mem_map_of_mem hy⟩ : S.map R.mkQ)=y.val) →
          finrank ℂ (labelledContactTensor403 C B)+finrank ℂ (range T.mulVecLin)*finrank ℂ (S.map R.mkQ) ≤
            finrank ℂ (labelledContactTensor403 A B)+finrank ℂ Z*finrank ℂ (S.map R.mkQ) := by
  classical
  obtain ⟨d,F,gF,hgF,hS⟩ := actual_upper_word_sections447 s hR
  obtain ⟨gM,hgM,hMixed⟩ := mixed_enlarged_radical_full379 s hR hSeed
  obtain ⟨p,hp,hSat⟩ := literal_full_support_saturation368 s
  let g := (gF*gM)*∏ i, p i
  have hg : g≠0 := mul_ne_zero (mul_ne_zero hgF hgM)
    (Finset.prod_ne_zero_iff.mpr (fun i _ => hp i))
  refine ⟨d,F,g,hg,?_⟩
  intro m T hFull hMax hf hs
  dsimp only
  intro hG hD
  let x₀ := upperRawPoint447 s m T
  have hguard : (eval x₀ gF * eval x₀ gM) * ∏ i, eval x₀ (p i) ≠ 0 := by
    simpa only [g,map_mul,map_prod] using hG
  have hGF := left_ne_zero_of_mul (left_ne_zero_of_mul hguard)
  have hGM := right_ne_zero_of_mul (left_ne_zero_of_mul hguard)
  have hGP i := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hguard) i (Finset.mem_univ _)
  let S := extendedContact308 Sum.inl (fanRawWord307 s) x₀
  let Z := ker (F.map (eval x₀)).mulVecLin
  let R := rawRadialSpan313 (literalMarkPack294 m)
  have hWord : (fun i => eval x₀ (fanRawWord307 s i)) = fun i => T i.1 i.2 := by
    have hJac := (show ((literalJacPoly294 a b c r).map (eval (literalMarkPack294 m))) *ᵥ
        (fun i => T i.1 i.2)=0 by rw [eval_literalJac294,literalMarkOf_pack294]; exact hf)
    exact (exact_gram_free363 s (literalMarkPack294 m) _ (hR _) hJac hD).2
  have hMark : literalMarkOf294 (x₀ ∘ Sum.inl)=m := literalMarkOf_pack294 m
  have ht : slices293 (fun i => eval x₀ (fanRawWord307 s i))=T := by rw [hWord]; rfl
  have hS0 : S=stationaryRadials368 m ⊔ stationaryContactSum368 m T := by
    change extendedContact308 Sum.inl (fanRawWord307 s) x₀=_
    rw [actual_contact_stationary370,hMark,ht]
  have hCon : literalJac293 (literalMarkOf294 (x₀ ∘ Sum.inl)) *ᵥ
      (fun i => eval x₀ (fanRawWord307 s i))=0 := by rw [hMark,hWord]; exact hf
  have hP := (actual_flag_support_comparison370 Sum.inl (fanRawWord307 s) x₀ hCon).1
  obtain ⟨hFlag,hSections⟩ := hS m T hGF hD
  have hZ (z) (hz : z∈Z) : dotProductEquiv ℂ (Fin a × Fin b) z∈S.dualAnnihilator := (hFlag z).mp hz
  have hInc : range T.mulVecLin≤Z := by
    rintro _ ⟨u,rfl⟩
    apply (hFlag _).mpr
    apply hP
    rw [ht]
    exact ⟨u,rfl⟩
  have hRS : R≤S := fan_actual_contact_contains_radial320 Sum.inl (fanRawWord307 s) x₀
  have hSat0 := hSat m T hR hMax hf hs hD hGP
  have hMix := hMixed m T hFull hMax hf hs hD hGM
  refine ⟨?_, ?_⟩
  · ext z
    rw [actualCoefficient460,Submodule.mem_inf,Submodule.mem_iInf]
    exact ⟨fun hz => ⟨(hFlag z).mp hz,fun i => (Finset.notMem_empty _ i.property).elim⟩,
      fun hz => (hFlag z).mpr hz.1⟩
  intro A C B hA hB hC hContact
  apply actual_chosen_upper_from_columns445 m S Z T (Submodule.inclusion hInc)
    (Submodule.inclusion_injective hInc) (fun _ => rfl) A C B hZ hRS
    (mixedActualRadical374 m T) hContact
  intro f hF
  obtain ⟨D,hRad,hCompat,hRead⟩ := actual_upper_velocity425 m T S A B f hF hA hB
  obtain ⟨v,M,N,δ,hT,hM,hMN,hN0,hN1,hExt,hLabel⟩ :=
    hSections D (actual_prescribed_tangency_arc427 m T D hMax hf hRad hCompat)
  refine ⟨v,M,N,D,δ,hM,hMN,hN0,hN1,hRead,hExt,fun i z => hLabel i z.val (hC i z),?_ ,?_⟩
  · intro i
    have hh := full_upper_pair_tangent431 Sum.inl (fanRawWord307 s) x₀ v
    rw [hMark,ht] at hh
    exact hh hSat0 hT i
  · intro i z η hr _ _
    apply hMix i z.val.val (hC i z)
    · change dotProductEquiv ℂ (Fin a × Fin b) z.val.val∈
        (stationaryRadials368 m ⊔ stationaryContactSum368 m T).dualAnnihilator
      rw [← hS0]
      exact hZ _ z.val.property
    · exact hr
    · exact hT i

#print axioms full_actual_contact_upper_aligned493
end
end RectangularH3.FortyEight.SmallWide
