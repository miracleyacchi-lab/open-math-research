import SharedSpineCase3aSchubertCoordinateRepair
import SharedSpineRawPairExactDualCoordinate
import SharedSpineRawPairNormalQuotient
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap MvPolynomial

set_option maxHeartbeats 1100000 in
/-- Consume the fixed-P observation Q at the selected raw point. The
coordinate repair changes neither the physical quotient nor any label,
and the resulting frames are exactly those required by ordinary Schubert. -/
theorem actual_case3a_schubert_raw_to_native
    {a b r : ℕ} {I E F : Type} [Fintype E] [Fintype F] [DecidableEq E]
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (marks : I → Fin r)
    (A : I → Matrix (Fin a × Fin b) F ℂ) (C : Matrix E (Fin a × Fin b) ℂ)
    (Q : MvPolynomial (I × E × F) ℂ)
    (hE : finrank ℂ (Pair a b ⧸ radialSpan x y) = Fintype.card E)
    (hK : ∀ i, LinearMap.range (A i).mulVecLin =
      LinearMap.ker (rawPairNormalConstraint x y (marks i)).mulVecLin)
    (hQ : eval (fun t => (C * A t.1) t.2.1 t.2.2) Q ≠ 0) :
    let R := radialSpan x y
    ∃ (e : Dual ℂ (Pair a b ⧸ R) ≃ₗ[ℂ] (E → ℂ)) (A' : I → Matrix E F ℂ),
      (∀ i, LinearMap.range (A' i).mulVecLin =
        (((LinearMap.range (pairDLinear (x (marks i)) (y (marks i)))).map R.mkQ).dualAnnihilator).map
          e.toLinearMap) ∧
      eval (fun t => (A' t.1) t.2.1 t.2.2) Q ≠ 0 := by
  classical
  let R := radialSpan x y
  let V i := LinearMap.range (pairDLinear (x (marks i)) (y (marks i)))
  let D := rawPairDualCoordinate.toLinearMap.comp R.mkQ.dualMap
  have hD : Function.Injective D :=
    rawPairDualCoordinate.injective.comp (LinearMap.dualMap_injective_of_surjective R.mkQ_surjective)
  have hDE : finrank ℂ (Dual ℂ (Pair a b ⧸ R)) = finrank ℂ (E → ℂ) := by
    rw [Subspace.dual_finrank_eq,Module.finrank_pi,hE]
  let e₀ := LinearEquiv.ofFinrankEq (R := ℂ) (Dual ℂ (Pair a b ⧸ R)) (E → ℂ) hDE
  let g := (D.comp e₀.symm.toLinearMap).toMatrix'
  have hg : g.mulVecLin = D.comp e₀.symm.toLinearMap := by
    change g.toLin' = _
    exact Matrix.toLin'_toMatrix' _
  have hMap i : LinearMap.range (A i).mulVecLin =
      ((V i).map R.mkQ).dualAnnihilator.map D := by
    rw [hK,rawPairNormalConstraint_exact_dual_coordinates]
    change ((R ⊔ V i).dualAnnihilator).map rawPairDualCoordinate.toLinearMap =
      ((V i).map R.mkQ).dualAnnihilator.map D
    rw [← raw_pair_normal_is_quotient_annihilator,← Submodule.map_comp]
  have hCol i j : (A i).col j ∈ ((V i).map R.mkQ).dualAnnihilator.map D := by
    rw [← hMap]
    refine ⟨Pi.single j 1,?_⟩
    ext u
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.col]
  choose b hb hDb using hCol
  let A₀ (i : I) : Matrix E F ℂ := fun u j => e₀ (b i j) u
  have hFact i : g * A₀ i = A i := by
    ext u j
    have hColEq : (A₀ i).col j = e₀ (b i j) := rfl
    change g.mulVec ((A₀ i).col j) u = _
    change g.mulVecLin ((A₀ i).col j) u = _
    rw [hg,hColEq,LinearMap.comp_apply,LinearEquiv.coe_coe,e₀.symm_apply_apply,hDb]
    rfl
  have hGInj : Function.Injective g.mulVecLin := by
    rw [hg]
    exact hD.comp e₀.symm.injective
  have hA₀ i : LinearMap.range (A₀ i).mulVecLin =
      ((V i).map R.mkQ).dualAnnihilator.map e₀.toLinearMap := by
    apply Submodule.map_injective_of_injective hGInj
    rw [← LinearMap.range_comp,← Matrix.mulVecLin_mul,hFact,hMap,← Submodule.map_comp,hg]
    congr 1
    ext v
    simp
  have hQ₀ : eval (fun t => ((C*g) * A₀ t.1) t.2.1 t.2.2) Q ≠ 0 := by
    simpa only [Matrix.mul_assoc,hFact] using hQ
  obtain ⟨B,hB,hQ'⟩ := actual_case3a_schubert_invertible_coordinates A₀ Q (C*g) hQ₀
  let eB := B.toLinearEquiv (Pi.basisFun ℂ E) (isUnit_iff_ne_zero.mpr hB)
  have heB : eB.toLinearMap = B.mulVecLin := by
    change B.toLin (Pi.basisFun ℂ E) (Pi.basisFun ℂ E) = _
    rw [Matrix.toLin_eq_toLin',Matrix.toLin'_apply']
  refine ⟨e₀.trans eB,fun i => B * A₀ i,?_,hQ'⟩
  intro i
  rw [Matrix.mulVecLin_mul,LinearMap.range_comp,hA₀]
  change (((V i).map R.mkQ).dualAnnihilator.map e₀.toLinearMap).map B.mulVecLin =
    ((V i).map R.mkQ).dualAnnihilator.map (eB.toLinearMap.comp e₀.toLinearMap)
  rw [heB,Submodule.map_comp]

#print axioms actual_case3a_schubert_raw_to_native
end RectangularH3.SharedSpine.Literal
