import CoreFanCanonicalQuotientSection592

namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module Polynomial
noncomputable section

/-- Retain the actual polynomial section itself and its regular parameters
so that the same section can be read in physical quotient coordinates. -/
theorem actual_flag_section593 {K I J V : Type*} [Field K] [Infinite K]
    [Fintype I] [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
    (F : Matrix I J K[X]) (X : Matrix V J K) (e : K[X]) (he : e.eval 0≠0)
    (hF : ∀ t : K, e.eval t≠0 → (atParam F t).rank≤(atParam F 0).rank)
    (hS : ∀ t : K, e.eval t≠0 →
      finrank K ((ker (atParam F t).mulVecLin).map X.mulVecLin) ≤
        finrank K ((ker (atParam F 0).mulVecLin).map X.mulVecLin))
    (z : ((ker (atParam F 0).mulVecLin).map X.mulVecLin).dualAnnihilator) :
    ∃ (N : Matrix V Unit K[X]) (g : K[X]), g.eval 0≠0 ∧
      (∀ t, g.eval t≠0 → e.eval t≠0) ∧
      dotProductEquiv K V ((atParam N 0).col ())=z.val ∧
      ∀ t, g.eval t≠0 → dotProductEquiv K V ((atParam N t).col ()) ∈
        ((ker (atParam F t).mulVecLin).map X.mulVecLin).dualAnnihilator := by
  classical
  let d := dotProductEquiv K V
  obtain ⟨Z,g,hg,hZ⟩ := polynomial_actual_outer_frame143 F X e he hF hS
  have hz : d.symm z.val ∈ range (atParam Z 0).mulVecLin := by
    apply ((hZ 0 hg).2 _).mpr
    intro v hv
    have hh := (Submodule.mem_dualAnnihilator _).mp z.property v hv
    change d (d.symm z.val) v = 0
    rwa [LinearEquiv.apply_symm_apply]
  obtain ⟨u,hu⟩ := hz
  let U : Matrix V Unit K := Matrix.of fun i _ => u i
  let N := Z*U.map Polynomial.C
  have hn (t : K) : (atParam N t).col ()=atParam Z t *ᵥ u := by
    rw [show atParam N t=atParam Z t*U by simp [N,atParam_mul,atParam_const]]
    rfl
  have hN0 : d ((atParam N 0).col ())=z.val := by
    rw [hn]
    exact (congrArg d hu).trans (d.apply_symm_apply _)
  have hNa (t : K) (ht : g.eval t≠0) :
      d ((atParam N t).col ())∈((ker (atParam F t).mulVecLin).map X.mulVecLin).dualAnnihilator := by
    rw [hn]
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro v hv
    exact ((hZ t ht).2 _).mp (LinearMap.mem_range_self _ u) v hv
  exact ⟨N,g,hg,fun t ht => (hZ t ht).1,hN0,hNa⟩

/-- Retain the base border rank along a strengthened regular arc. -/
theorem actual_flag_section_rank_stratum593 {K I J V : Type*} [Field K] [Infinite K]
    [Fintype I] [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
    (F : Matrix I J K[X]) (X : Matrix V J K) (e : K[X]) (he : e.eval 0≠0)
    (hF : ∀ t : K, e.eval t≠0 → (atParam F t).rank≤(atParam F 0).rank)
    (hS : ∀ t : K, e.eval t≠0 → (atParam F t).rank=(atParam F 0).rank →
      finrank K ((ker (atParam F t).mulVecLin).map X.mulVecLin) ≤
        finrank K ((ker (atParam F 0).mulVecLin).map X.mulVecLin))
    (z : ((ker (atParam F 0).mulVecLin).map X.mulVecLin).dualAnnihilator) :
    ∃ (N : Matrix V Unit K[X]) (g : K[X]), g.eval 0≠0 ∧
      (∀ t, g.eval t≠0 → e.eval t≠0) ∧
      dotProductEquiv K V ((atParam N 0).col ())=z.val ∧
      ∀ t, g.eval t≠0 → dotProductEquiv K V ((atParam N t).col ()) ∈
        ((ker (atParam F t).mulVecLin).map X.mulVecLin).dualAnnihilator := by
  classical
  obtain ⟨P,Q,hPQ⟩ := range_compression131 (atParam F 0)
  let G := P.map Polynomial.C * F * Q.map Polynomial.C
  have hG (t : K) : atParam G t=P*atParam F t*Q := by simp [G,atParam_mul,atParam_const]
  have h0 : G.det.eval 0 ≠ 0 := by
    rw [eval_det,hG,hPQ,Matrix.det_one]
    exact one_ne_zero
  have hBase (t : K) (ht : (e*G.det).eval t≠0) : e.eval t≠0 :=
    (mul_ne_zero_iff.mp (by simpa only [eval_mul] using ht)).1
  have hs (t : K) (ht : (e*G.det).eval t≠0) :
      finrank K ((ker (atParam F t).mulVecLin).map X.mulVecLin) ≤
        finrank K ((ker (atParam F 0).mulVecLin).map X.mulVecLin) := by
    have ht' : e.eval t≠0 ∧ G.det.eval t≠0 :=
      mul_ne_zero_iff.mp (by simpa only [eval_mul] using ht)
    have hDet := ht'.2
    rw [eval_det,hG] at hDet
    have hr : (atParam F 0).rank ≤ (P*atParam F t*Q).rank := by
      simpa only [Fintype.card_fin] using (rank_of_det_ne_zero hDet).ge
    exact hS t ht'.1 ((hF t ht'.1).antisymm
      (hr.trans ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))))
  obtain ⟨N,g,hg,hGe,hN0,hNa⟩ := actual_flag_section593 F X (e*G.det)
    (by simp [he,h0]) (fun t ht => hF t (hBase t ht)) hs z
  exact ⟨N,g,hg,fun t ht => hBase t (hGe t ht),hN0,hNa⟩

/-- The section used to compute the physical quotient derivative is
the original whole-contact section on the very same bordered arc. -/
theorem actual_flag_quotient_jet593 {I J V Y : Type*}
    [Fintype I] [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
    [AddCommGroup Y] [Module ℂ Y]
    (F : Matrix I J ℂ[X]) (X : Matrix V J ℂ) (e : ℂ[X]) (he : e.eval 0≠0)
    (hF : ∀ t : ℂ, e.eval t≠0 → (atParam F t).rank≤(atParam F 0).rank)
    (hS : ∀ t : ℂ, e.eval t≠0 → (atParam F t).rank=(atParam F 0).rank →
      finrank ℂ ((ker (atParam F t).mulVecLin).map X.mulVecLin) ≤
        finrank ℂ ((ker (atParam F 0).mulVecLin).map X.mulVecLin))
    (M : (V → ℂ) →ₗ[ℂ] Y) (hM : Function.Surjective M)
    (hRad : ∀ t, e.eval t≠0 → ker M≤(ker (atParam F t).mulVecLin).map X.mulVecLin)
    (s : ℂ) (dF : Matrix I J ℂ) (hF1 : pCoeff 1 F=s • atParam F 0+dF)
    (z : ((ker (atParam F 0).mulVecLin).map X.mulVecLin).dualAnnihilator)
    (l : Module.Dual ℂ (I → ℂ)) (hl : ∀ v, l (atParam F 0 *ᵥ v)=z.val (X *ᵥ v)) :
    ∃ (L : ℂ → Module.Dual ℂ Y) (dL : Module.Dual ℂ Y) (g : ℂ[X]),
      g.eval 0≠0 ∧ (∀ t, g.eval t≠0 → e.eval t≠0) ∧
      (∀ v, L 0 (M v)=z.val v) ∧ (∀ y, HasDerivAt (fun t => L t y) (dL y) 0) ∧
      (∀ t, g.eval t≠0 → M.dualMap (L t)∈((ker (atParam F t).mulVecLin).map X.mulVecLin).dualAnnihilator) ∧
      ∀ v ∈ ker (atParam F 0).mulVecLin, dL (M (X *ᵥ v))=l (dF *ᵥ v) := by
  obtain ⟨N,g,hg,hGe,hN0,hNa⟩ := actual_flag_section_rank_stratum593 F X e he hF hS z
  let dN := pCoeff 1 N-s • atParam N 0
  obtain ⟨L,dL,hD,hL,hD'⟩ := canonical_quotient_section_jet592 F X N g hg
    (fun t ht => hF t (hGe t ht)) hNa M hM (fun t ht => hRad t (hGe t ht)) s dF dN hF1
    (by simp [dN]) l (fun v => by rw [hN0]; exact hl v)
  refine ⟨L,dL,g,hg,hGe,fun v => ?_,hD,fun t ht => ?_,hD'⟩
  · rw [hL 0 hg,hN0]
    simp
  · have he : M.dualMap (L t)=(1-s*t) • (dotProductEquiv ℂ V ((atParam N t).col ())) :=
      LinearMap.ext (hL t ht)
    rw [he]
    exact Submodule.smul_mem _ _ (hNa t ht)

#print axioms actual_flag_section_rank_stratum593
#print axioms actual_flag_quotient_jet593
end
end RectangularH3.Projective.MotionLift
