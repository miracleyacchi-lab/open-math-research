import CoreFanRealizedWordChargeReadout554

namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module Polynomial
noncomputable section

/-- A representative satisfying the whole-border differential equation is
obtained from the actual outer flag on the same regular polynomial arc. -/
theorem actual_flag_representative563 {K I J V : Type*} [Field K] [Infinite K]
    [Fintype I] [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
    (F : Matrix I J K[X]) (X : Matrix V J K) (e : K[X]) (he : e.eval 0≠0)
    (hF : ∀ t : K, e.eval t≠0 → (atParam F t).rank≤(atParam F 0).rank)
    (hS : ∀ t : K, e.eval t≠0 →
      finrank K ((ker (atParam F t).mulVecLin).map X.mulVecLin) ≤
        finrank K ((ker (atParam F 0).mulVecLin).map X.mulVecLin))
    (s : K) (dF : Matrix I J K) (hF1 : pCoeff 1 F=s • atParam F 0+dF)
    (z : ((ker (atParam F 0).mulVecLin).map X.mulVecLin).dualAnnihilator)
    (l : Module.Dual K (I → K)) (hl : ∀ v, l (atParam F 0 *ᵥ v)=z.val (X *ᵥ v)) :
    ∃ z' : Module.Dual K (V → K),
      ∀ v ∈ ker (atParam F 0).mulVecLin, z' (X *ᵥ v)=l (dF *ᵥ v) := by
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
  let DN := pCoeff 1 N-s • atParam N 0
  refine ⟨d (DN.col ()),fun v hv => ?_⟩
  exact actual_border_arc_kernel_first143 F X N g hg
    (fun t ht => hF t (hZ t ht).1) hNa s dF DN hF1
    (by simp [DN]) l (fun y => by rw [hN0]; exact hl y) v hv

/-- Retain the base border rank along a strengthened regular arc. -/
theorem actual_flag_representative_rank_stratum563 {K I J V : Type*} [Field K] [Infinite K]
    [Fintype I] [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
    (F : Matrix I J K[X]) (X : Matrix V J K) (e : K[X]) (he : e.eval 0≠0)
    (hF : ∀ t : K, e.eval t≠0 → (atParam F t).rank≤(atParam F 0).rank)
    (hS : ∀ t : K, e.eval t≠0 → (atParam F t).rank=(atParam F 0).rank →
      finrank K ((ker (atParam F t).mulVecLin).map X.mulVecLin) ≤
        finrank K ((ker (atParam F 0).mulVecLin).map X.mulVecLin))
    (s : K) (dF : Matrix I J K) (hF1 : pCoeff 1 F=s • atParam F 0+dF)
    (z : ((ker (atParam F 0).mulVecLin).map X.mulVecLin).dualAnnihilator)
    (l : Module.Dual K (I → K)) (hl : ∀ v, l (atParam F 0 *ᵥ v)=z.val (X *ᵥ v)) :
    ∃ z' : Module.Dual K (V → K),
      ∀ v ∈ ker (atParam F 0).mulVecLin, z' (X *ᵥ v)=l (dF *ᵥ v) := by
  classical
  obtain ⟨P,Q,hPQ⟩ := range_compression131 (atParam F 0)
  let G := P.map Polynomial.C * F * Q.map Polynomial.C
  have hG (t : K) : atParam G t=P*atParam F t*Q := by simp [G,atParam_mul,atParam_const]
  have h0 : G.det.eval 0 ≠ 0 := by
    rw [eval_det,hG,hPQ,Matrix.det_one]
    exact one_ne_zero
  refine actual_flag_representative563 F X (e*G.det) (by simp [he,h0]) (fun t ht => ?_)
    (fun t ht => ?_) s dF hF1 z l hl
  · exact hF t (mul_ne_zero_iff.mp (by simpa only [eval_mul] using ht)).1
  · have ht' : e.eval t≠0 ∧ G.det.eval t≠0 :=
      mul_ne_zero_iff.mp (by simpa only [eval_mul] using ht)
    have hDet := ht'.2
    rw [eval_det,hG] at hDet
    have hr : (atParam F 0).rank ≤ (P*atParam F t*Q).rank := by
      simpa only [Fintype.card_fin] using (rank_of_det_ne_zero hDet).ge
    exact hS t ht'.1 ((hF t ht'.1).antisymm
      (hr.trans ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))))

#print axioms actual_flag_representative563
#print axioms actual_flag_representative_rank_stratum563
end
end RectangularH3.Projective.MotionLift
