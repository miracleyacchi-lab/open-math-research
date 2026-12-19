import CoreFanPhysicalRestoredTest388
import CoreFanRecordCellCharge275

/-! Each retained high-contact cell is tested once. This route to the
high tested-rank terminal does not count duplicate shared crosses. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module
noncomputable section
variable {p s k B g : ℕ} {O T : Type} [Fintype O] [DecidableEq O]
  [AddCommGroup T] [Module ℂ T]

def physicalRestoredHighDeriv390 {C H : Type*}
    (mark : Fin k ↪ Fin p)
    (F : FanPrivate344 (Fin k) O (Fin B)) (L : Fin k → Matrix (Fin B) O ℂ)
    (J : T →ₗ[ℂ] (((ReserveNonmark192 mark s × O) → ℂ) ×
      range (fanPrivateProject344 F L)))
    (cells : C ↪ PhysicalMixedCell387 mark s B) (owner : C → H)
    (test : H → (O → ℂ) →ₗ[ℂ] (Fin g → ℂ)) :
    (T × PhysicalPrivateGen388 k B) →ₗ[ℂ] (C → Fin g → ℂ) :=
  (coreCellEval275 owner test).comp
    ((LinearMap.pi (fun c => LinearMap.proj (cells c))).comp
      (physicalMixedRestoreDerivative388 mark F L J))

theorem physical_restored_high_test_rank390 {C H : Type*} [Fintype C]
    (mark : Fin k ↪ Fin p)
    (F : FanPrivate344 (Fin k) O (Fin B)) (L : Fin k → Matrix (Fin B) O ℂ)
    (J : T →ₗ[ℂ] (((ReserveNonmark192 mark s × O) → ℂ) ×
      range (fanPrivateProject344 F L))) (hJ : Function.Surjective J)
    (cells : C ↪ PhysicalMixedCell387 mark s B) (owner : C → H)
    (test : H → (O → ℂ) →ₗ[ℂ] (Fin g → ℂ))
    (ht : ∀ h, Function.Surjective (test h)) :
    finrank ℂ (range (physicalRestoredHighDeriv390 mark F L J cells owner test)) =
      Fintype.card C * g := by
  classical
  have hR : Function.Surjective
      (LinearMap.pi (fun c => LinearMap.proj (cells c)) :
        (PhysicalMixedCell387 mark s B → O → ℂ) →ₗ[ℂ] (C → O → ℂ)) := by
    intro r
    refine ⟨Function.extend cells r 0,?_⟩
    funext i
    exact Function.Injective.extend_apply cells.injective r 0 i
  have hs : Function.Surjective (physicalRestoredHighDeriv390 mark F L J cells owner test) :=
    (core_cell_eval_onto275 owner test ht).comp
      (hR.comp (physical_mixed_restore_derivative_onto388 mark F L J hJ))
  rw [LinearMap.range_eq_top.mpr hs,finrank_top]
  exact core_cell_charge_count275

#print axioms physical_restored_high_test_rank390
end
end RectangularH3.FortyEight.SmallWide
