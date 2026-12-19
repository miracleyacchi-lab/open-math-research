import CoreFanMixedSameImage370

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module RectangularH3.Projective.MotionLift
noncomputable section

/-- Equality of literal pair-test images keeps the actual contact input
kernel fixed, not just its dimension. -/
theorem mixed_contact_input_same372 {a b c r : ℕ}
    (m : Mark293 a b c r) (T U : Matrix (Fin a × Fin b) (Fin c) ℂ) (i : Fin r)
    (hRange : LinearMap.range (fixedPairMatrix364 m i*U).mulVecLin =
      LinearMap.range (fixedPairMatrix364 m i*T).mulVecLin) :
    LinearMap.ker (literalBorderFirst365 m U i) =
      LinearMap.ker (literalBorderFirst365 m T i) := by
  classical
  let X := literalPairMatrix362 m i
  let Q := fixedPairMatrix364 m i
  have hQ : Q=X.transpose := rfl
  have hTest (C : Matrix (Fin a × Fin b) (Fin c) ℂ) (v : PairArm300 a b → ℂ) :
      v ∈ LinearMap.ker (literalBorderFirst365 m C i) ↔
        dotProductEquiv ℂ (PairArm300 a b) v ∈
          (LinearMap.range (Q*C).mulVecLin).dualAnnihilator := by
    rw [LinearMap.mem_ker]
    have hv : v ᵥ* (Q*C)=C.transpose *ᵥ (X *ᵥ v) := by
      calc
        _ = (Q*C).transpose *ᵥ v := by
          simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose (Q*C).transpose v
        _ = _ := by rw [Matrix.transpose_mul,hQ,Matrix.transpose_transpose,← Matrix.mulVec_mulVec]
    change dotProductEquiv ℂ (Fin c) (C.transpose *ᵥ (X *ᵥ v))=0 ↔ _
    rw [← hv,show (0 : Module.Dual ℂ (Fin c → ℂ))=dotProductEquiv ℂ (Fin c) 0 by rw [map_zero]]
    constructor
    · intro h
      have h' := (dotProductEquiv ℂ (Fin c)).injective h
      apply (Submodule.mem_dualAnnihilator _).mpr
      rintro _ ⟨z,rfl⟩
      change v ⬝ᵥ ((Q*C) *ᵥ z)=0
      rw [dotProduct_mulVec,h',zero_dotProduct]
    · intro h
      apply congrArg (dotProductEquiv ℂ (Fin c))
      funext j
      have h' := (Submodule.mem_dualAnnihilator _).mp h _ ⟨Pi.single j 1,rfl⟩
      change v ⬝ᵥ ((Q*C) *ᵥ Pi.single j 1)=0 at h'
      rw [dotProduct_mulVec,dotProduct_single_one] at h'
      exact h'
  ext v
  rw [hTest,hTest,show LinearMap.range (Q*U).mulVecLin=LinearMap.range (Q*T).mulVecLin from hRange]

#print axioms mixed_contact_input_same372
end
end RectangularH3.FortyEight.SmallWide
