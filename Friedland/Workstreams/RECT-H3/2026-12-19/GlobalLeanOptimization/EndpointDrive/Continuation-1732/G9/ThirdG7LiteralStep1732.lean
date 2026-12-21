import ThirdG7ActualResidualNondegenerate1732
import ThirdG7DonorStepCover1624

namespace RectangularH3.ThirdG9
open Matrix
variable {K I P Q S : Type*} [Field K] [Fintype I] [Fintype P] [Fintype Q]
  [Fintype S] [DecidableEq P] [DecidableEq Q] [DecidableEq S]

omit [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q] [DecidableEq S] in
noncomputable def g7ActualRepresentativeEvaluation
    (U : Matrix I P K) (V : Matrix Q I K) (p : P → I) (q : Q → I)
    (eL : (g7LiteralStacked V p).ker ≃ₗ[K] (S → K))
    (eR : (g7LiteralStacked Uᵀ q).ker ≃ₗ[K] (S → K)) :
    (S → K) →ₗ[K] (S → K) →ₗ[K] K where
  toFun x :=
    { toFun y := dotProduct (eL.symm x).val (eR.symm y).val
      map_add' y z := by rw [map_add]; exact dotProduct_add (eL.symm x).val (eR.symm y).val (eR.symm z).val
      map_smul' a y := by rw [map_smul]; exact dotProduct_smul _ _ _ }
  map_add' x x' := by
    apply LinearMap.ext
    intro y
    change dotProduct (eL.symm (x+x')).val (eR.symm y).val = _
    rw [map_add]
    exact add_dotProduct _ _ _
  map_smul' a x := by
    apply LinearMap.ext
    intro y
    change dotProduct (eL.symm (a • x)).val (eR.symm y).val = _
    rw [map_smul]
    exact smul_dotProduct _ _ _

/-- The existing four-way residual branch consumer on the same literal
representatives; its nondegeneracy is now supplied internally. -/
theorem g7_original_representative_step
    (U : Matrix I P K) (V : Matrix Q I K) (p : P → I) (q : Q → I)
    (hp : (U.submatrix p id).det ≠ 0) (hq : (Vᵀ.submatrix q id).det ≠ 0)
    (hVU : V * U = 0)
    (eL : (g7LiteralStacked V p).ker ≃ₗ[K] (S → K))
    (eR : (g7LiteralStacked Uᵀ q).ker ≃ₗ[K] (S → K))
    (x : (g7LiteralStacked V p).ker) (y : (g7LiteralStacked Uᵀ q).ker)
    (hxy : dotProduct x.val y.val = 0) :
    ∃ c : G7StepChart S, ∃ z : c.Slots → K,
      g7StepPair (g7ActualRepresentativeEvaluation U V p q eL eR) c z =
        (eL x,eR y) ∧
      (c.leftRaised = true ↔ x ≠ 0) ∧ (c.rightRaised = true ↔ y ≠ 0) := by
  classical
  let F := g7ActualRepresentativeEvaluation U V p q eL eR
  have hF : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro a ha
    have h0 : F a = 0 := LinearMap.mem_ker.mp ha
    let v := eL.symm a
    have hv : (v.val ∘ p, V *ᵥ v.val) = 0 := LinearMap.mem_ker.mp v.property
    have hp' : v.val ∘ p = 0 := congrArg Prod.fst hv
    have hV' : V *ᵥ v.val = 0 := congrArg Prod.snd hv
    have hPair (w : I → K) (hw1 : Uᵀ *ᵥ w = 0) (hw2 : w ∘ q = 0) :
        dotProduct v.val w = 0 := by
      let w' : (g7LiteralStacked Uᵀ q).ker :=
        ⟨w,LinearMap.mem_ker.mpr (Prod.ext hw2 hw1)⟩
      have hEval := LinearMap.congr_fun h0 (eR w')
      change dotProduct v.val (eR.symm (eR w')).val = 0 at hEval
      rw [eR.symm_apply_apply] at hEval
      exact hEval
    have hz : v.val = 0 := g7_actual_left_representative_zero U V p q hp hq hVU
      v.val hV' hp' hPair
    have hz' : v = 0 := Subtype.ext hz
    apply eL.symm.injective
    simpa only [map_zero] using hz'
  have hxy' : F (eL x) (eR y) = 0 := by
    change dotProduct (eL.symm (eL x)).val (eR.symm (eR y)).val = 0
    simpa only [eL.symm_apply_apply,eR.symm_apply_apply] using hxy
  obtain ⟨c,z,hxz,hl,hr,_⟩ := g7_actual_step_chart_cover F hF _ _ hxy'
  refine ⟨c,z,hxz,hl.trans ?_,hr.trans ?_⟩
  · rw [← map_zero eL]
    exact not_congr eL.injective.eq_iff
  · rw [← map_zero eR]
    exact not_congr eR.injective.eq_iff

#print axioms g7_original_representative_step
end RectangularH3.ThirdG9
