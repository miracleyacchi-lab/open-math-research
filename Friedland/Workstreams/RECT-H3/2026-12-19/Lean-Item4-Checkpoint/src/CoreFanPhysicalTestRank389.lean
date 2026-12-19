import CoreFanPhysicalRestoredTest388

/-! Finite-rank form of the tested common physical derivative for
direct use in the charged rank terminal. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module
open scoped Matrix
noncomputable section
variable {p s k B m u g : ℕ} {O T : Type} [Fintype O] [DecidableEq O]
  [AddCommGroup T] [Module ℂ T]

def physicalRestoredTestDeriv389
    (mark : Fin k ↪ Fin p)
    (F : FanPrivate344 (Fin k) O (Fin B)) (L : Fin k → Matrix (Fin B) O ℂ)
    (J : T →ₗ[ℂ] (((ReserveNonmark192 mark s × O) → ℂ) ×
      range (fanPrivateProject344 F L)))
    (cross : Fin m × Fin u → PhysicalMixedDomain387 mark s B)
    (test : Fin m → (O → ℂ) →ₗ[ℂ] (Fin g → ℂ)) :
    (T × PhysicalPrivateGen388 k B) →ₗ[ℂ] (Fin m × Fin u → Fin g → ℂ) := by
  classical
  let Rdv := physicalMixedRestoreDerivative388 mark F L J
  let E := physicalMixedCellReadout376 (s:=s) (B:=B) mark
  exact (coreSmallEval278 (E ∘ cross) test).comp
    (Matrix.toLin'.toLinearMap.comp
      ((Matrix.transposeLinearEquiv (PhysicalMixedCell387 mark s B) O ℂ ℂ).toLinearMap.comp Rdv))

theorem physical_restored_test_rank389
    (mark : Fin k ↪ Fin p)
    (F : FanPrivate344 (Fin k) O (Fin B)) (L : Fin k → Matrix (Fin B) O ℂ)
    (J : T →ₗ[ℂ] (((ReserveNonmark192 mark s × O) → ℂ) ×
      range (fanPrivateProject344 F L))) (hJ : Function.Surjective J)
    (cross : Fin m × Fin u → PhysicalMixedDomain387 mark s B)
    (hc : LinearIndependent ℂ cross)
    (test : Fin m → (O → ℂ) →ₗ[ℂ] (Fin g → ℂ))
    (ht : ∀ i, Function.Surjective (test i)) :
    finrank ℂ (range (physicalRestoredTestDeriv389 mark F L J cross test)) = m*u*g := by
  have hs : Function.Surjective (physicalRestoredTestDeriv389 mark F L J cross test) := by
    intro y
    obtain ⟨t,h⟩ := physical_restored_mixed_tests_onto388 mark F L J hJ cross hc test ht y
    exact ⟨t,funext h⟩
  rw [LinearMap.range_eq_top.mpr hs,finrank_top]
  repeat rw [Module.finrank_pi_fintype]
  simp

#print axioms physical_restored_test_rank389
end
end RectangularH3.FortyEight.SmallWide
