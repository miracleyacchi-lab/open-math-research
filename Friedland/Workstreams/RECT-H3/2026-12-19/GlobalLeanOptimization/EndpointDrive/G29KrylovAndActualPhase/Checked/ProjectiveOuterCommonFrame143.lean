import ProjectiveActualNormalizedArc143
namespace RectangularH3.Projective
open Matrix LinearMap Module Polynomial Filter
open scoped Topology
noncomputable section
variable {I J V : Type*} [Fintype I] [Fintype J] [Fintype V] [DecidableEq J] [DecidableEq V]
theorem actual_outer_frame_on_common_arc143
    (F : Matrix I J ℂ[X]) (X : Matrix V J ℂ) (e : ℂ[X]) (he : e.eval 0≠0)
    (hF : ∀ t : ℂ, e.eval t≠0 → (atParam F t).rank≤(atParam F 0).rank)
    (hS : ∀ t : ℂ, e.eval t≠0 →
      finrank ℂ ((ker (atParam F t).mulVecLin).map X.mulVecLin) ≤
      finrank ℂ ((ker (atParam F 0).mulVecLin).map X.mulVecLin))
    (s : ℂ) :
    let Z (t : ℂ) := ((ker (atParam F t).mulVecLin).map X.mulVecLin).dualAnnihilator
    ∃ (L : ℂ → Z 0 →ₗ[ℂ] (V → ℂ)) (D : Z 0 →ₗ[ℂ] (V → ℂ)),
      (∀ z, dotProductEquiv ℂ V (L 0 z)=z.val ∧ HasDerivAt (fun t => L t z) (D z) 0) ∧
      ∀ᶠ t in 𝓝 (0:ℂ), e.eval t≠0 ∧ ∀ z, dotProductEquiv ℂ V (L t z)∈Z t := by
  classical
  intro Z
  obtain ⟨g,hg,hge,hPath⟩ := actual_outer_polynomial_columns_same_base143 F X e he hF hS s
  let b := Module.finBasis ℂ (Z 0)
  choose N v hBase hCoeff hMem using fun i => hPath (b i)
  have hSections (i : Fin (finrank ℂ (Z 0))) :=
    actual_outer_normalized_arc143 (N i) (v i) s (hCoeff i) Z g hg (hMem i)
  choose l hzero hDer hOuter using hSections
  let L (t : ℂ) := b.constr ℂ (fun i => l i t)
  let D := b.constr ℂ (fun i => (v i).col ())
  refine ⟨L,D,?_,?_⟩
  · intro z
    constructor
    · have hEq : (dotProductEquiv ℂ V).toLinearMap.comp (L 0)=(Z 0).subtype := by
        apply b.ext
        intro i
        change dotProductEquiv ℂ V (L 0 (b i))=(b i).val
        rw [show L 0 (b i)=l i 0 from b.constr_basis ℂ _ i,hzero,hBase]
      exact LinearMap.congr_fun hEq z
    · simp only [L,D,Basis.constr_apply_fintype]
      exact HasDerivAt.fun_sum fun i _ => (hDer i).const_smul (b.repr z i)
  · have hAll : ∀ᶠ t in 𝓝 (0:ℂ), ∀ i, dotProductEquiv ℂ V (l i t)∈Z t :=
      Filter.eventually_all.2 hOuter
    filter_upwards [((g.hasDerivAt (0:ℂ)).continuousAt.eventually_ne hg).mono hge,hAll] with t ht hl
    refine ⟨ht,fun z => ?_⟩
    simp only [L,Basis.constr_apply_fintype,map_sum,map_smul]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hl i))
#print axioms actual_outer_frame_on_common_arc143
end
end RectangularH3.Projective
