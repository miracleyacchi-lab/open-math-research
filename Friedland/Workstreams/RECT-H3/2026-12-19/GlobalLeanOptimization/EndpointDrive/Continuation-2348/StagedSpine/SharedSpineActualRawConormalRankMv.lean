import SharedSpineActualOriginalNormalMvChart


namespace RectangularH3.SharedSpine.Literal
open Matrix MvPolynomial Module LinearMap

/-- A nonzero guard retaining the actual conormal support rank on the
same multivariable raw normal chart used in witness transfer. -/
theorem actual_raw_conormal_rank_mv_guard {Z : Type} {a b c : ℕ}
    (N : RawIndex a b c → MvPolynomial Z ℂ) (v₀ : Z → ℂ) :
    ∃ G : MvPolynomial Z ℂ, eval v₀ G ≠ 0 ∧ ∀ v : Z → ℂ, eval v G ≠ 0 →
      finrank ℂ (LinearMap.range (rawNormal (fun i => eval v₀ (N i)))) ≤
        finrank ℂ (LinearMap.range (rawNormal (fun i => eval v (N i)))) := by
  classical
  let F (v : Z → ℂ) := rawNormal (fun i => eval v (N i))
  let W := LinearMap.range (F v₀)
  let p := finrank ℂ W
  let e : W ≃ₗ[ℂ] (Fin p → ℂ) := (Module.finBasis ℂ W).equivFun
  obtain ⟨L₀,hL₀⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  obtain ⟨R₀,hR₀⟩ := (F v₀).rangeRestrict.exists_rightInverse_of_surjective (F v₀).range_rangeRestrict
  let L := e.toLinearMap.comp L₀
  let R := R₀.comp e.symm.toLinearMap
  let S (v : Z → ℂ) : Matrix (Fin p) (Fin p) ℂ := ((L.comp (F v)).comp R).toMatrix'
  have hS0 : S v₀ = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_one]
    unfold S
    rw [Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro v
    change e (L₀ (F v₀ (R₀ (e.symm v)))) = v
    have hr (w : W) : F v₀ (R₀ w) = w.val := congrArg Subtype.val (LinearMap.congr_fun hR₀ w)
    have hl (w : W) : L₀ w.val = w := LinearMap.congr_fun hL₀ w
    rw [hr,hl,e.apply_symm_apply]
  let A : Matrix (Fin p) (Fin p) (MvPolynomial Z ℂ) := fun i j =>
    ∑ k : RawIndex a b c, MvPolynomial.C (L (rawNormalCoeff k (R (Pi.single j 1))) i) * N k
  have hA (v : Z → ℂ) : A.map (MvPolynomial.eval v) = S v := by
    ext i j
    unfold S
    rw [LinearMap.toMatrix'_apply]
    change eval v (∑ k : RawIndex a b c,
      MvPolynomial.C (L (rawNormalCoeff k (R (Pi.single j 1))) i) * N k) =
      L (F v (R (Pi.single j 1))) i
    simp only [map_sum,map_mul,MvPolynomial.eval_C,F,rawNormal,LinearMap.sum_apply,LinearMap.smul_apply,
      map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm]
  have hDet (v : Z → ℂ) : eval v A.det = (S v).det := by
    rw [← hA]
    exact (eval v).map_det A
  refine ⟨A.det,by rw [hDet,hS0,Matrix.det_one]; exact one_ne_zero,?_⟩
  intro v hv
  have hr := Matrix.rank_of_det_ne_zero (hDet v ▸ hv)
  rw [Fintype.card_fin] at hr
  have hx : (S v).rank = finrank ℂ (LinearMap.range ((L.comp (F v)).comp R)) := by
    unfold S
    change finrank ℂ (LinearMap.range (((L.comp (F v)).comp R).toMatrix'.toLin')) = _
    rw [Matrix.toLin'_toMatrix']
  have hbound : finrank ℂ (LinearMap.range ((L.comp (F v)).comp R)) ≤
      finrank ℂ (LinearMap.range (L.comp (F v))) :=
    Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  have hbound' : finrank ℂ (LinearMap.range (L.comp (F v))) ≤
      finrank ℂ (LinearMap.range (F v)) := by
    rw [LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _
  rw [hx] at hr
  change p ≤ finrank ℂ (LinearMap.range (F v))
  rw [← hr]
  exact hbound.trans hbound'

#print axioms actual_raw_conormal_rank_mv_guard
end RectangularH3.SharedSpine.Literal
