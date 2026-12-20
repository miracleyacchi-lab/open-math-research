import SharedSpineRawNormalRankExtend

namespace RectangularH3.SharedSpine.Literal
open Matrix Polynomial Module LinearMap

/-- Nonzero polynomial guard retaining the rank of the actual raw
conormal at the base of the original moving normal. -/
theorem actual_raw_normal_rank_lower_guard {a b c : ℕ}
    (N : RawIndex a b c → ℂ[X]) :
    ∃ Q : ℂ[X], Q.eval 0 ≠ 0 ∧ ∀ t, Q.eval t ≠ 0 →
      finrank ℂ (LinearMap.range (rawNormal fun i => (N i).eval 0)) ≤
        finrank ℂ (LinearMap.range (rawNormal fun i => (N i).eval t)) := by
  classical
  let F (t : ℂ) := rawNormal (fun i => (N i).eval t)
  let W := LinearMap.range (F 0)
  let p := finrank ℂ W
  let e : W ≃ₗ[ℂ] (Fin p → ℂ) := (Module.finBasis ℂ W).equivFun
  obtain ⟨L₀,hL₀⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  obtain ⟨R₀,hR₀⟩ := (F 0).rangeRestrict.exists_rightInverse_of_surjective (F 0).range_rangeRestrict
  let L := e.toLinearMap.comp L₀
  let R := R₀.comp e.symm.toLinearMap
  let S (t : ℂ) : Matrix (Fin p) (Fin p) ℂ := ((L.comp (F t)).comp R).toMatrix'
  have hS0 : S 0 = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_one]
    unfold S
    rw [Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro v
    change e (L₀ (F 0 (R₀ (e.symm v)))) = v
    have hr (w : W) : F 0 (R₀ w) = w.val := congrArg Subtype.val (LinearMap.congr_fun hR₀ w)
    have hl (w : W) : L₀ w.val = w := LinearMap.congr_fun hL₀ w
    rw [hr,hl,e.apply_symm_apply]
  have hPol (i j : Fin p) : ∃ q : ℂ[X], ∀ t, q.eval t = S t i j := by
    obtain ⟨q,hq,-⟩ := rawNormal_polynomial_probe N (R (Pi.single j 1))
      ((LinearMap.proj i).comp L)
    exact ⟨q, fun t => by unfold S; rw [hq, LinearMap.toMatrix'_apply]; rfl⟩
  choose Q hQ using hPol
  let A : Matrix (Fin p) (Fin p) ℂ[X] := Q
  have hA (t : ℂ) : A.map (Polynomial.evalRingHom t) = S t := by
    ext i j
    exact hQ i j t
  have hDet (t : ℂ) : A.det.eval t = (S t).det := by
    rw [← hA]
    exact (Polynomial.evalRingHom t).map_det A
  refine ⟨A.det,by rw [hDet,hS0,Matrix.det_one]; exact one_ne_zero,?_⟩
  intro t ht
  have hr := Matrix.rank_of_det_ne_zero (hDet t ▸ ht)
  rw [Fintype.card_fin] at hr
  have hx : (S t).rank = finrank ℂ (LinearMap.range ((L.comp (F t)).comp R)) := by
    unfold S
    change finrank ℂ (LinearMap.range (((L.comp (F t)).comp R).toMatrix'.toLin')) = _
    rw [Matrix.toLin'_toMatrix']
  have hbound : finrank ℂ (LinearMap.range ((L.comp (F t)).comp R)) ≤
      finrank ℂ (LinearMap.range (L.comp (F t))) :=
    Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  have hbound' : finrank ℂ (LinearMap.range (L.comp (F t))) ≤
      finrank ℂ (LinearMap.range (F t)) := by
    rw [LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _
  rw [hx] at hr
  change p ≤ finrank ℂ (LinearMap.range (F t))
  rw [← hr]
  exact hbound.trans hbound'

#print axioms actual_raw_normal_rank_lower_guard
end RectangularH3.SharedSpine.Literal
