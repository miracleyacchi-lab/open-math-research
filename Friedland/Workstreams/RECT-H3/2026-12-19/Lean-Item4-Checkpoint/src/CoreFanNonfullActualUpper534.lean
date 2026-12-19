import CoreFanUpperWordSections447
import CoreFanChosenUpperColumns445
import CoreFanActualUpperVelocity425
import CoreFanPrescribedTangencyArc427
import CoreFanActualNonfull340
import CoreFanActualContactQuotient370
import CoreFanMixedCommonGeneric378

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Contact
open RectangularH3.Projective.MotionLift
noncomputable section

set_option maxHeartbeats 950000 in
/-- Nonfull analogue: at P=Z there is no enlarged radical or
saturation transport to prove; the genuine common radical suffices. -/
theorem nonfull_actual_contact_upper534 {a b c r : ℕ} {I J : Type*}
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
        T.rank<c →
        (∀ n : Mark293 a b c r, (literalJac293 n).rank≤(literalJac293 m).rank) →
        literalJac293 m *ᵥ (fun p => T p.1 p.2)=0 →
        (∀ (n : Mark293 a b c r) (g : Fiber293 a b c → ℂ),
          (literalJac293 n).rank = (literalJac293 m).rank →
          literalJac293 n *ᵥ g=0 → (slices293 g).rank≤T.rank) →
        let x₀ := upperRawPoint447 s m T
        eval x₀ g≠0 →
        eval (Sum.elim (literalMarkPack294 m) (fun _ : J => 0)) (fanRawPolyDen307 s)≠0 →
        let S := extendedContact308 Sum.inl (fanRawWord307 s) x₀
        let Z := ker (F.map (eval x₀)).mulVecLin
        let R := rawRadialSpan313 (literalMarkPack294 m)
        Z = range T.mulVecLin ∧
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
  choose p hp hCommon using fun i : Fin r => mixed_common_radical_generic378 s i hR hSeed
  let g := gF*∏ i, p i
  have hg : g≠0 := mul_ne_zero hgF (Finset.prod_ne_zero_iff.mpr (fun i _ => hp i))
  refine ⟨d,F,g,hg,?_⟩
  intro m T hNon hMax hf hSupp
  dsimp only
  intro hG hD
  let x₀ := upperRawPoint447 s m T
  have hguard : eval x₀ gF * ∏ i, eval x₀ (p i) ≠ 0 := by
    simpa only [g,map_mul,map_prod] using hG
  have hGF := left_ne_zero_of_mul hguard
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
  have hNonS := fan_actual_nonfull_contact340 Sum.inl (fanRawWord307 s) x₀ hCon
    (by rw [hMark]; exact hMax) (by rw [hMark,ht]; exact hSupp) (by rwa [ht])
  change S = _ at hNonS
  rw [ht] at hNonS
  have hPZ := fan_actual_support_eq_flag340 Sum.inl (fanRawWord307 s) x₀ (by
    rw [ht]; exact hNonS)
  rw [ht] at hPZ
  refine ⟨le_antisymm (fun z hz => ?_) hInc,?_⟩
  · have hh := hZ _ hz
    rw [← hPZ] at hh
    obtain ⟨u,hu⟩ := hh
    exact ⟨u,(dotProductEquiv ℂ (Fin a × Fin b)).injective hu⟩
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
    rw [hNonS]
    have hEq := (actual_tangency_eq_contact_test370 m T i).le
      (Submodule.mem_map_of_mem (hT i))
    exact hEq.1
  · intro i z η hr _ _
    have hz := hZ z.val.val z.val.property
    rw [← hPZ] at hz
    obtain ⟨u,hu⟩ := hz
    have hTu : T *ᵥ u=z.val.val := (dotProductEquiv ℂ (Fin a × Fin b)).injective hu
    rw [← hTu]
    have hQ : (fixedPairMatrix364 m i*T) *ᵥ u=0 := by
      rw [← Matrix.mulVec_mulVec,hTu]
      exact hC i z
    exact hCommon i m T x₀ (hGP i) rfl hWord u hQ η hr (pairMotion362 v i) (hT i)

#print axioms nonfull_actual_contact_upper534
end
end RectangularH3.FortyEight.SmallWide
