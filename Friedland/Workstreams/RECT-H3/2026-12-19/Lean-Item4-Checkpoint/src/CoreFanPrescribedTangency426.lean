import CoreFanFullStationaryTangent365

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module RectangularH3.Projective.MotionLift
noncomputable section

/-- Any conormal velocity that kills the original radial columns and
satisfies each literal bordered contact compatibility is the conormal
part of a tangent on the original Jacobian incidence. -/
theorem actual_prescribed_contact_tangency426 {a b c r : ℕ} (m : Mark293 a b c r)
    (T S : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (hRad : ∀ j l, ∑ p : Fin a × Fin b, m.x j p.1*m.y j p.2*S p l=0)
    (hCompat : ∀ j, dotProductEquiv ℂ (Fin a × Fin b) (S *ᵥ m.z j) ∈
      (contactImage132 (literalBorderFirst365 m T j)
        (literalBorderHess365 m T j) (literalPairMatrix362 m j).mulVecLin).dualAnnihilator) :
    ∃ v : Mark293 a b c r,
      (∀ i, pairMotion362 v i ∈ ker (literalBorderFirst365 m T i)) ∧
      literalJacVelocity357 m v *ᵥ (fun p => T p.1 p.2) +
        literalJac293 m *ᵥ (fun p => S p.1 p.2)=0 := by
  classical
  let D := literalBorderFirst365 m T
  let H := literalBorderHess365 m T
  let X := fun j => (literalPairMatrix362 m j).mulVecLin
  let E := fun j => (dotProductEquiv ℂ (Fin a × Fin b) (S *ᵥ m.z j)).comp (X j)
  choose η z hEq _ using fun j => solve_contact_stationary355 (D j) (H j)
    (literal_hess_symmetric365 m T j) (E j)
    (stationary_radical_from_contact361 (D j) (H j) (X j) _ (hCompat j))
  let v : Mark293 a b c r :=
    ⟨fun j k => (η j).val (.inl k), fun j k => (η j).val (.inr k), z⟩
  have hη' (j : Fin r) : (η j).val=pairMotion362 v j := by
    funext p
    cases p <;> rfl
  refine ⟨v,fun j => (hη' j) ▸ (η j).property,assemble_stationary_literal_jet362 m v T S hRad ?_ ?_⟩
  · intro j
    have hj : D j (η j).val=0 := LinearMap.mem_ker.mp (η j).property
    have hvec : T.transpose *ᵥ ((literalPairMatrix362 m j) *ᵥ (η j).val)=0 := by
      apply (dotProductEquiv ℂ (Fin c)).injective
      simpa only [D,literalBorderFirst365,LinearMap.comp_apply,Matrix.mulVecLin_apply,
        LinearEquiv.coe_coe,map_zero] using hj
    rwa [← hη']
  · intro j w
    have hj := DFunLike.congr_fun (hEq j) w
    have heval : (T.transpose *ᵥ ((literalPairMatrix362 m j) *ᵥ w)) ⬝ᵥ z j =
        ((literalPairMatrix362 m j) *ᵥ w) ⬝ᵥ (T *ᵥ z j) := by
      have hV := Matrix.vecMul_transpose T.transpose ((literalPairMatrix362 m j) *ᵥ w)
      rw [Matrix.transpose_transpose] at hV
      rw [dotProduct_mulVec,hV]
    change (literalHessMatrix362 m T j *ᵥ (η j).val) ⬝ᵥ w +
      (T.transpose *ᵥ ((literalPairMatrix362 m j) *ᵥ w)) ⬝ᵥ z j +
      (S *ᵥ m.z j) ⬝ᵥ ((literalPairMatrix362 m j) *ᵥ w)=0 at hj
    rw [heval,dotProduct_comm (S *ᵥ m.z j)] at hj
    rw [← hη',dotProduct_add]
    linear_combination hj

#print axioms actual_prescribed_contact_tangency426
end
end RectangularH3.FortyEight.SmallWide
