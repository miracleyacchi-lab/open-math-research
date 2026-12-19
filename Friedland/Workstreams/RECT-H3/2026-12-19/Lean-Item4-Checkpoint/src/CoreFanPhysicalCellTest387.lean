import CoreFanPhysicalChartCells376
import CoreFanFoldedLow280

/-! A derivative expressed in the actual scalar/private cell codec
tests the physical prequotient columns. No independence after radial
projection is assumed. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module
open scoped Matrix
noncomputable section

variable {p s k B m u g : ℕ} {O T : Type}
  [AddCommGroup T] [Module ℂ T]

abbrev PhysicalMixedCell387 (mark : Fin k ↪ Fin p) (s B : ℕ) :=
  ReserveNonmark192 mark s ⊕ (Fin k × Fin B)

abbrev PhysicalMixedDomain387 (mark : Fin k ↪ Fin p) (s B : ℕ) :=
  ↥(physicalCellRecord323 (physicalFirst376 (s:=s) mark) (physicalSecond376 (B:=B)))

/-- Surjective mixed-chart differential gives surjective actual selected
cross tests, using their independence *before* the radial quotient. -/
theorem physical_cell_record_tests_onto387
    (mark : Fin k ↪ Fin p)
    (J : T →ₗ[ℂ] (PhysicalMixedCell387 mark s B → O → ℂ))
    (hJ : Function.Surjective J)
    (cross : Fin m × Fin u → PhysicalMixedDomain387 mark s B)
    (hc : LinearIndependent ℂ cross)
    (test : Fin m → (O → ℂ) →ₗ[ℂ] (Fin g → ℂ))
    (ht : ∀ i, Function.Surjective (test i)) :
    ∀ y : Fin m × Fin u → Fin g → ℂ, ∃ t : T, ∀ j,
      test j.1 ((Matrix.of (J t))ᵀ *ᵥ
        (physicalMixedCellReadout376 mark (cross j))) = y j := by
  classical
  intro y
  let E := physicalMixedCellReadout376 (s:=s) (B:=B) mark
  have hE : LinearIndependent ℂ (fun j => E (cross j)) :=
    hc.map' E.toLinearMap (LinearMap.ker_eq_bot.mpr E.injective)
  obtain ⟨F,hF⟩ := core_small_eval_onto278 (fun j => E (cross j)) hE test ht y
  obtain ⟨t,ht'⟩ := hJ F.toMatrix'ᵀ
  refine ⟨t,fun j => ?_⟩
  rw [ht']
  change test j.1 (F.toMatrix'ᵀᵀ *ᵥ E (cross j)) = _
  rw [Matrix.transpose_transpose,LinearMap.toMatrix'_mulVec]
  exact congrFun hF j

#print axioms physical_cell_record_tests_onto387
end
end RectangularH3.FortyEight.SmallWide
