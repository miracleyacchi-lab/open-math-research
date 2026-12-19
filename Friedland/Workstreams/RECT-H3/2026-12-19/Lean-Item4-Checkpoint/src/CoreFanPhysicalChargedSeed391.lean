import CoreFanPhysicalTestRank389
import CoreFanTestRank378

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module
noncomputable section

/-- At the common seed, freeze private basis variables along the genuine
Gale lift. The low test rank is derived from the intrinsic mixed jet. -/
theorem physical_low_charged_seed391
    {a b c w g k p s B : ℕ} {O T U X Z Z₀ : Type}
    [Fintype O] [DecidableEq O]
    [AddCommGroup T] [Module ℂ T] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Z₀] [Module ℂ Z₀]
    (hw : 0<w) (hwL : w<L a b) (hg : 0<g) (hE : w+g≤deficit a b c)
    (hFee : coreFanFee276 a b c w g (k*(L a b-w)*g))
    (mark : Fin k ↪ Fin p)
    (F : FanPrivate344 (Fin k) O (Fin B)) (L₀ : Fin k → Matrix (Fin B) O ℂ)
    (J : T →ₗ[ℂ] (((ReserveNonmark192 mark s × O) → ℂ) ×
      range (fanPrivateProject344 F L₀))) (hJ : Function.Surjective J)
    (cross : Fin k × Fin (L a b-w) → PhysicalMixedDomain387 mark s B)
    (hc : LinearIndependent ℂ cross)
    (test : Fin k → (O → ℂ) →ₗ[ℂ] (Fin (w+g) → ℂ))
    (ht : ∀ i, Function.Surjective (test i))
    (gale : U →ₗ[ℂ] T) (hV : J.comp gale = 0)
    (aux : (T × PhysicalPrivateGen388 k B) →ₗ[ℂ] X)
    (flag : X →ₗ[ℂ] Z) (dg : U →ₗ[ℂ] Z₀) (chart : Z₀ ≃ₗ[ℂ] Z)
    (hFlag : (flag.comp aux).comp ((LinearMap.inl ℂ _ _).comp gale) = chart.toLinearMap.comp dg)
    (motion : X →ₗ[ℂ] (Fin k × Fin (L a b-w) → Fin (w+g) → ℂ))
    (hActual : physicalRestoredTestDeriv389 mark F L₀ J cross test + motion.comp aux = 0)
    (hCharge : 1+expected a b c*w ≤ finrank ℂ (range dg)+c*(w+g))
    (hSpace : finrank ℂ X ≤ (w+g)*(deficit a b c-(w+g))+k*(L a b-w)*w) :
    CoreFanChargedObstruction206 a b c := by
  let R := physicalRestoredTestDeriv389 mark F L₀ J cross test
  let G := (LinearMap.inl ℂ T (PhysicalPrivateGen388 k B)).comp gale
  have hVert : R.comp G = 0 := by
    have hz (v : U) : J (gale v) = 0 := LinearMap.congr_fun hV v
    have hR (v : U) :
        physicalMixedRestoreDerivative388 mark F L₀ J (gale v,0) = 0 := by
      funext i o
      cases i <;> simp [physicalMixedRestoreDerivative388,hz]
    ext v i j
    change (test i.1 ((Matrix.of (physicalMixedRestoreDerivative388 mark F L₀ J (gale v,0)))ᵀ *ᵥ
      (physicalMixedCellReadout376 mark (cross i)))) j = 0
    rw [hR]
    simp
  have hRank := physical_restored_test_rank389 mark F L₀ J hJ cross hc test ht
  apply core_fan_test_rank_obstruction378 hw hwL hg hE hFee R motion aux flag G hVert
    dg chart hFlag hActual hCharge hSpace
  rw [hRank]
  exact (fan_small_net_cost280 k (L a b) w g).le

#print axioms physical_low_charged_seed391
end
end RectangularH3.FortyEight.SmallWide
