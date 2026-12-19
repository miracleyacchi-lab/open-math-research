import CoreFanLowFixedArm380
import CoreFanTestRank378

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module
noncomputable section
variable {D Q V N : Type} [Fintype D] [Fintype Q]
    [Fintype V] [Fintype N] {k m p : ℕ}
local notation "U" => Fin m
local notation "P" => Fin p
variable {T R Z : Type*} [AddCommGroup T] [Module ℂ T]
    [AddCommGroup R] [Module ℂ R] [AddCommGroup Z] [Module ℂ Z]

/-- Count the variables of the fixed-arm graph exactly; the common
outer flag is paid once, and each selected cross pays for its own
in-arm movement only. -/
theorem fan_low_fixed_arm_rank381
    (F : Matrix Q D ℂ) (z : Matrix P Q ℂ)
    (v : Matrix N Q ℂ) (C : Fin k → Matrix D U ℂ) (E : Fin k → Matrix D V ℂ)
    (dF : T →ₗ[ℂ] Matrix Q D ℂ)
    (aux : T →ₗ[ℂ] (Matrix P N ℂ × (Fin k → Matrix V U ℂ)))
    (dZ : R →ₗ[ℂ] Z) (gale : R →ₗ[ℂ] T)
    (test : T →ₗ[ℂ] (Fin k → Matrix P U ℂ))
    (hTest : ∀ t i, test t i = z * (dF t * C i))
    (flag : (Matrix P N ℂ × (Fin k → Matrix V U ℂ)) →ₗ[ℂ] Z)
    (hGale : (flag.comp aux).comp gale = dZ)
    (hVertical : test.comp gale=0)
    (hIncidence : ∀ t i, z * (dF t * C i) + fanLowArmMotion380 F z v C E (aux t) i=0) :
    finrank ℂ (LinearMap.range test) + finrank ℂ (LinearMap.range dZ) ≤
      Fintype.card P * Fintype.card N + k * (Fintype.card V * Fintype.card U) := by
  have hActual : test + (fanLowArmMotion380 F z v C E).comp aux = 0 := by
    apply LinearMap.ext
    intro t
    funext i
    simpa only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.zero_apply,Pi.add_apply,Pi.zero_apply,hTest t i] using hIncidence t i
  have h := core_fan_test_rank_bound378 test (fanLowArmMotion380 F z v C E)
    aux flag gale hVertical dZ (LinearEquiv.refl ℂ Z) (by simpa using hGale) hActual
  simpa [Module.finrank_prod,Module.finrank_pi_fintype,Module.finrank_matrix] using h

#print axioms fan_low_fixed_arm_rank381
end
end RectangularH3.FortyEight.SmallWide
