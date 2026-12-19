import CoreFanActualContactLeftDefect370

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module

/-- In the full-column-support, zero-left-defect branch the fixed-pair
preimage has precisely the dimension of the actual restricted dual flag. -/
theorem actual_contact_full_flag_dimension391 {a b c r : ℕ}
    (m : Mark293 a b c r) (G : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (S : Submodule ℂ (Fin a × Fin b → ℂ))
    (hG : Function.Injective G.mulVecLin)
    (hS : range ((dotProductEquiv ℂ (Fin a × Fin b)).toLinearMap.comp G.mulVecLin) =
      S.dualAnnihilator) (i : Fin r) :
    finrank ℂ (ker (fixedPairMatrix364 m i * G).mulVecLin) =
      finrank ℂ ↥(S.dualAnnihilator ⊓
        (range (literalPairMatrix362 m i).mulVecLin).dualAnnihilator) := by
  let d := dotProductEquiv ℂ (Fin a × Fin b)
  let F := d.toLinearMap.comp G.mulVecLin
  let A := fixedPairMatrix364 m i
  let X := literalPairMatrix362 m i
  let K := ker (A * G).mulVecLin
  have hAX : A = X.transpose := rfl
  have hTest (v : Fin c → ℂ) :
      F v ∈ (range X.mulVecLin).dualAnnihilator ↔ v ∈ K := by
    rw [show K = ker (A * G).mulVecLin from rfl, LinearMap.mem_ker,
      Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec,hAX]
    constructor
    · intro hv
      funext j
      have hz := (Submodule.mem_dualAnnihilator _).mp hv _
        (LinearMap.mem_range_self X.mulVecLin (Pi.single j 1))
      change (G *ᵥ v) ⬝ᵥ (X *ᵥ Pi.single j 1) = 0 at hz
      rw [← Matrix.dotProduct_transpose_mulVec X, dotProduct_comm
        (Pi.single j 1), dotProduct_single_one] at hz
      exact hz
    · intro hv
      apply (Submodule.mem_dualAnnihilator _).mpr
      rintro _ ⟨w,rfl⟩
      change (G *ᵥ v) ⬝ᵥ (X *ᵥ w) = 0
      rw [← Matrix.dotProduct_transpose_mulVec X,hv,dotProduct_zero]
  have hMap : K.map F = S.dualAnnihilator ⊓ (range X.mulVecLin).dualAnnihilator := by
    apply le_antisymm
    · rintro _ ⟨v,hv,rfl⟩
      exact ⟨hS ▸ LinearMap.mem_range_self F v,(hTest v).mpr hv⟩
    · rintro w ⟨hw,ht⟩
      have h : w ∈ range F := hS.symm ▸ hw
      obtain ⟨v,rfl⟩ := h
      exact ⟨v,(hTest v).mp ht,rfl⟩
  change finrank ℂ K = _
  rw [← hMap]
  exact (Submodule.equivMapOfInjective F (d.injective.comp hG) K).finrank_eq

#print axioms actual_contact_full_flag_dimension391
end RectangularH3.FortyEight.SmallWide
