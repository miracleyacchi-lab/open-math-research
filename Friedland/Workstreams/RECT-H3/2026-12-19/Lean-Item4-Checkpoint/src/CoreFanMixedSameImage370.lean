import CoreFanFullStationarySaturation368

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module RectangularH3.Projective.MotionLift
noncomputable section

def mixedOuterFlag370 {a b c r : ℕ} (m : Mark293 a b c r)
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ) :
    Submodule ℂ (Module.Dual ℂ (Fin a × Fin b → ℂ)) :=
  (stationaryRadials368 m ⊔ stationaryContactSum368 m T).dualAnnihilator

theorem mixed_outer_radial370 {a b c r : ℕ}
    (m : Mark293 a b c r) (T : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (G : Fin a × Fin b → ℂ)
    (hG : dotProductEquiv ℂ (Fin a × Fin b) G ∈ mixedOuterFlag370 m T) (i : Fin r) :
    ∑ p : Fin a × Fin b, m.x i p.1*m.y i p.2*G p=0 := by
  let z : Fin a × Fin b → ℂ := fun p => m.x i p.1*m.y i p.2
  have hz : z ∈ stationaryRadials368 m := Submodule.subset_span ⟨i,rfl⟩
  have hz' : z ∈ stationaryRadials368 m ⊔ stationaryContactSum368 m T :=
    (show stationaryRadials368 m ≤ _ from le_sup_left) hz
  have h := (Submodule.mem_dualAnnihilator (dotProductEquiv ℂ (Fin a × Fin b) G)).mp hG z hz'
  change G ⬝ᵥ z=0 at h
  rw [dotProduct_comm] at h
  exact h

/-- Consequence of 368 for every label: the enlarged outer flag introduces
no new values under its actual pair test. The inclusion is deduced from
the same original radial-plus-contact span; there are no independent
flags or generic replacement row spaces. -/
theorem mixed_outer_same_pair_image370 {a b c r : ℕ}
    (m : Mark293 a b c r) (T : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (hSat : stationaryRadials368 m ⊔ stationaryContactSum368 m T =
        stationaryRadials368 m ⊔ stationaryTangencySum368 m T)
    (G : Fin a × Fin b → ℂ)
    (hG : dotProductEquiv ℂ (Fin a × Fin b) G ∈ mixedOuterFlag370 m T) (i : Fin r) :
    fixedPairMatrix364 m i *ᵥ G ∈
      LinearMap.range (fixedPairMatrix364 m i*T).mulVecLin := by
  classical
  let X := literalPairMatrix362 m i
  let Q := fixedPairMatrix364 m i
  let A := Q*T
  have hQ : Q=X.transpose := rfl
  change Q *ᵥ G ∈ LinearMap.range A.mulVecLin
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro ψ hψ
  obtain ⟨η,rfl⟩ := (dotProductEquiv ℂ (PairArm300 a b)).surjective ψ
  have hTest (v : Fin c → ℂ) : η ⬝ᵥ (A *ᵥ v)=0 :=
    (Submodule.mem_dualAnnihilator _).mp hψ _ ⟨v,rfl⟩
  have hz : η ᵥ* A=0 := by
    funext k
    have hh := hTest (Pi.single k 1)
    rwa [dotProduct_mulVec,dotProduct_single_one] at hh
  have hη : η ∈ LinearMap.ker (literalBorderFirst365 m T i) := by
    apply LinearMap.mem_ker.mpr
    change dotProductEquiv ℂ (Fin c) (T.transpose *ᵥ (X *ᵥ η))=0
    have h : T.transpose *ᵥ (X *ᵥ η)=η ᵥ* A := by
      rw [Matrix.mulVec_mulVec]
      rw [show T.transpose*X=A.transpose by rw [show A=Q*T from rfl,Matrix.transpose_mul,hQ,Matrix.transpose_transpose]]
      simpa only [Matrix.transpose_transpose] using (Matrix.vecMul_transpose A.transpose η).symm
    rw [h,hz,map_zero]
  have hp : X *ᵥ η ∈ stationaryTangencySum368 m T :=
    (le_iSup (fun j => (LinearMap.ker (literalBorderFirst365 m T j)).map
      (literalPairMatrix362 m j).mulVecLin) i) ⟨η,hη,rfl⟩
  have hp' : X *ᵥ η ∈ stationaryRadials368 m ⊔ stationaryContactSum368 m T := by
    rw [hSat]
    exact (show stationaryTangencySum368 m T ≤ _ from le_sup_right) hp
  have hh := (Submodule.mem_dualAnnihilator (dotProductEquiv ℂ (Fin a × Fin b) G)).mp hG _ hp'
  change G ⬝ᵥ (X *ᵥ η)=0 at hh
  change η ⬝ᵥ (Q *ᵥ G)=0
  rw [hQ,dotProduct_mulVec,Matrix.vecMul_transpose,dotProduct_comm]
  exact hh

#print axioms mixed_outer_same_pair_image370
end
end RectangularH3.FortyEight.SmallWide
