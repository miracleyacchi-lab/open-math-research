import CoreFanFullStationaryTangent365

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module
noncomputable section

/-- Output of the stationary rank restriction is exactly annihilation of
the original admissible pair tangent image; it is not merely a codimension
or a statement about a separately chosen linear model. -/
theorem stationary_range_annihilates_pair367 {a b c r : ℕ}
    (m : Mark293 a b c r) (T : Matrix (Fin a × Fin b) (Fin c) ℂ) (i : Fin r)
    (φ : Fin a × Fin b → ℂ)
    (hφ : (literalPairMatrix362 m i).transpose *ᵥ φ ∈
      LinearMap.range ((literalPairMatrix362 m i).transpose*T).mulVecLin) :
    dotProductEquiv ℂ (Fin a × Fin b) φ ∈
      ((LinearMap.ker (literalBorderFirst365 m T i)).map
        (literalPairMatrix362 m i).mulVecLin).dualAnnihilator := by
  classical
  let X := literalPairMatrix362 m i
  obtain ⟨q,hq⟩ := hφ
  apply (Submodule.mem_dualAnnihilator _).mpr
  rintro _ ⟨η,hη,rfl⟩
  have hA : T.transpose *ᵥ (X *ᵥ η)=0 := by
    apply (dotProductEquiv ℂ (Fin c)).injective
    have h := LinearMap.mem_ker.mp hη
    simpa only [literalBorderFirst365,LinearMap.comp_apply,Matrix.mulVecLin_apply,
      LinearEquiv.coe_coe,map_zero,X] using h
  change φ ⬝ᵥ (X *ᵥ η)=0
  have hφ' : (X.transpose*T) *ᵥ q = X.transpose *ᵥ φ := hq
  have hX : φ ᵥ* X=X.transpose *ᵥ φ := by
    simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose X.transpose φ
  have hT : (X *ᵥ η) ᵥ* T=T.transpose *ᵥ (X *ᵥ η) := by
    simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose T.transpose (X *ᵥ η)
  rw [dotProduct_mulVec,hX,← hφ',← Matrix.mulVec_mulVec,dotProduct_comm,
    dotProduct_mulVec, Matrix.vecMul_transpose X, dotProduct_mulVec,hT,hA,zero_dotProduct]

#print axioms stationary_range_annihilates_pair367
end
end RectangularH3.FortyEight.SmallWide
