import CoreFanPhysicalTestRank389
import CoreFanPhysicalHighTest390
import CoreFanFoldedTested377
import CoreFanTestRank378

/-! Use the verified physical tests in the actual charged comparator.
The extra private generators are frozen along the original vertical
Gale direction, so no new vertical flag rank is presumed. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module
noncomputable section
variable {p s n B : ℕ} {O T U X Z Z₀ W : Type}
  [Fintype O] [DecidableEq O] [AddCommGroup T] [Module ℂ T]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Z₀] [Module ℂ Z₀]
  [AddCommGroup W] [Module ℂ W]

def frozenGale399 (gale : U →ₗ[ℂ] T) : U →ₗ[ℂ] (T × PhysicalPrivateGen388 n B) :=
  gale.prod 0

theorem physical_restored_frozen_gale399
    (mark : Fin n ↪ Fin p) (F : FanPrivate344 (Fin n) O (Fin B))
    (P : Fin n → Matrix (Fin B) O ℂ)
    (J : T →ₗ[ℂ] (((ReserveNonmark192 mark s × O) → ℂ) ×
      range (fanPrivateProject344 F P)))
    (gale : U →ₗ[ℂ] T) (hGale : J.comp gale=0) :
    (physicalMixedRestoreDerivative388 mark F P J).comp (frozenGale399 gale)=0 := by
  apply LinearMap.ext
  intro u
  funext i d
  have hz : J (gale u) = 0 := LinearMap.congr_fun hGale u
  rcases i with i | ⟨i,j⟩
  · change (J (gale u)).1 (i,d) = 0
    rw [hz]
    rfl
  · change ((J (gale u)).2.val i + F i * (0 : Matrix (Fin B) (Fin B) ℂ)) d j = 0
    rw [hz, Matrix.mul_zero,add_zero]
    rfl

/-- This is the last rank step for whichever exact physical tests
are selected. The actual contact incidence and the chart of the
same Gale flag remain explicit rather than baked into a rank claim. -/
theorem physical_restored_charged399
    {a b c w g fee overhead : ℕ}
    (hw : 0<w) (hwL : w<L a b) (hg : 0<g) (hE : w+g≤deficit a b c)
    (hFee : coreFanFee276 a b c w g fee)
    (mark : Fin n ↪ Fin p) (F : FanPrivate344 (Fin n) O (Fin B))
    (P : Fin n → Matrix (Fin B) O ℂ)
    (J : T →ₗ[ℂ] (((ReserveNonmark192 mark s × O) → ℂ) ×
      range (fanPrivateProject344 F P)))
    (read : (PhysicalMixedCell387 mark s B → O → ℂ) →ₗ[ℂ] W)
    (motion : X →ₗ[ℂ] W) (aux : (T × PhysicalPrivateGen388 n B) →ₗ[ℂ] X)
    (flagRead : X →ₗ[ℂ] Z)
    (gale : U →ₗ[ℂ] T) (hVertical : J.comp gale=0)
    (dZ : U →ₗ[ℂ] Z₀) (chart : Z₀ ≃ₗ[ℂ] Z)
    (hChart : (flagRead.comp aux).comp (frozenGale399 gale)=chart.toLinearMap.comp dZ)
    (hActual : read.comp (physicalMixedRestoreDerivative388 mark F P J) + motion.comp aux=0)
    (hCharge : 1+expected a b c*w ≤ finrank ℂ (range dZ)+c*(w+g))
    (hSpace : finrank ℂ X ≤ (w+g)*(deficit a b c-(w+g))+overhead)
    (hCost : overhead+fee ≤ finrank ℂ (range (read.comp (physicalMixedRestoreDerivative388 mark F P J)))) :
    CoreFanChargedObstruction206 a b c := by
  have hgale : (read.comp (physicalMixedRestoreDerivative388 mark F P J)).comp
      (frozenGale399 gale)=0 := by
    rw [LinearMap.comp_assoc,physical_restored_frozen_gale399 mark F P J gale hVertical,
      LinearMap.comp_zero]
  exact core_fan_test_rank_obstruction378 hw hwL hg hE hFee _ motion aux flagRead
    (frozenGale399 gale) hgale dZ chart hChart hActual hCharge hSpace hCost

#print axioms physical_restored_frozen_gale399
#print axioms physical_restored_charged399
end
end RectangularH3.FortyEight.SmallWide
