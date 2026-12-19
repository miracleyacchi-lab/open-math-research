import CoreFanMotionGaleNullity350

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap RectangularH3.Projective.MotionLift Module
noncomputable section

set_option maxHeartbeats 1100000 in
theorem literal_seed_gale_coeffs343 {a b c r : ℕ} {H : Type*}
    [Fintype H] [DecidableEq H]
    (s : H ⊕ Fin c ≃ Fin r) (m : Mark293 a b c r)
    (C : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (h : literalJac293 m *ᵥ (fun q => C q.1 q.2)=0)
    (hS : IsUnit ((literalThird343 s m).submatrix _root_.id Sum.inr).det) :
    let Z := literalThird343 s m
    let Γ := normalizedSeedGale341 Z
    let S := Z.submatrix _root_.id Sum.inr
    let Kp := fun i => seedPairSpace343 m (s i)
    let D := fun i => Fin (finrank ℂ (Kp i))
    let B : (i : H ⊕ Fin c) → D i → Fin a × Fin b → ℂ :=
      fun i j => ((Module.finBasis ℂ (Kp i) j : Kp i) : Fin a × Fin b → ℂ)
    ∃ f : Matrix ((i : H ⊕ Fin c) × D i) Unit ℂ,
      pairValues B f = C * Z ∧ fixedPairGale B Γ * f = 0 ∧
      (pairValues B f).submatrix _root_.id Sum.inr = C * S := by
  classical
  dsimp only
  let Z := literalThird343 s m
  let Kp := fun i => seedPairSpace343 m (s i)
  let ba (i : H ⊕ Fin c) := Module.finBasis ℂ (Kp i)
  let B (i : H ⊕ Fin c) (j : Fin (finrank ℂ (Kp i))) : Fin a × Fin b → ℂ := (ba i j).val
  obtain ⟨w,hw⟩ := seedCoeffWord_of_columns350 Kp ba (C*Z)
    (literal_seed_readout_mem343 s m C h)
  have ht := descended_seed_gale341 Z C hS
  have hgw : (fixedPairGale B (normalizedSeedGale341 Z)).mulVec w=0 :=
    (gale_coeff_relation_iff350 B _ w).mpr (hw.symm ▸ ht.1)
  refine ⟨asColumn133 w, hw, ?_, ?_⟩
  · ext p u
    cases u
    exact congrFun hgw p
  · rw [show pairValues B (asColumn133 w)=C*Z from hw]
    exact ht.2

#print axioms literal_seed_gale_coeffs343
end
end RectangularH3.FortyEight.SmallWide
