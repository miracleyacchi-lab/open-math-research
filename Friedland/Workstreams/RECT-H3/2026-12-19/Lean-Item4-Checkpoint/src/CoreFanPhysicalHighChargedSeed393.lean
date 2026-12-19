import CoreFanPhysicalHighTest390
import CoreFanFoldedHigh277
import CoreFanTestRank378

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module
noncomputable section

/-- At the common seed, freeze private basis variables along the genuine
Gale lift. The high test rank is derived from the intrinsic mixed jet. -/
theorem physical_high_charged_seed393
    {a b c w g k p s B : ℕ} {O T U X Z Z₀ C H : Type} [Fintype C]
    [Fintype O] [DecidableEq O]
    [AddCommGroup T] [Module ℂ T] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Z₀] [Module ℂ Z₀]
    (hw : 0<w) (hwL : w<L a b) (hg : 0<g) (hE : w+g≤deficit a b c)
    (hk : k ≤ L a b-w)
    (hCell : Fintype.card C = k*(L a b-k+1))
    (hFee : coreFanFee276 a b c w g (k*(L a b-w-k+1)*g))
    (mark : Fin k ↪ Fin p)
    (F : FanPrivate344 (Fin k) O (Fin B)) (L₀ : Fin k → Matrix (Fin B) O ℂ)
    (J : T →ₗ[ℂ] (((ReserveNonmark192 mark s × O) → ℂ) ×
      range (fanPrivateProject344 F L₀))) (hJ : Function.Surjective J)
    (cells : C ↪ PhysicalMixedCell387 mark s B) (owner : C → H)
    (test : H → (O → ℂ) →ₗ[ℂ] (Fin g → ℂ))
    (ht : ∀ i, Function.Surjective (test i))
    (gale : U →ₗ[ℂ] T) (hV : J.comp gale = 0)
    (aux : (T × PhysicalPrivateGen388 k B) →ₗ[ℂ] X)
    (flag : X →ₗ[ℂ] Z) (dg : U →ₗ[ℂ] Z₀) (chart : Z₀ ≃ₗ[ℂ] Z)
    (hFlag : (flag.comp aux).comp ((LinearMap.inl ℂ _ _).comp gale) = chart.toLinearMap.comp dg)
    (motion : X →ₗ[ℂ] (C → Fin g → ℂ))
    (hActual : physicalRestoredHighDeriv390 mark F L₀ J cells owner test + motion.comp aux = 0)
    (hCharge : 1+expected a b c*w ≤ finrank ℂ (range dg)+c*(w+g))
    (hSpace : finrank ℂ X ≤ (w+g)*(deficit a b c-(w+g))+k*w*g) :
    CoreFanChargedObstruction206 a b c := by
  let R := physicalRestoredHighDeriv390 mark F L₀ J cells owner test
  let G := (LinearMap.inl ℂ T (PhysicalPrivateGen388 k B)).comp gale
  have hVert : R.comp G = 0 := by
    have hz (v : U) : J (gale v) = 0 := LinearMap.congr_fun hV v
    have hR (v : U) :
        physicalMixedRestoreDerivative388 mark F L₀ J (gale v,0) = 0 := by
      funext i o
      cases i <;> simp [physicalMixedRestoreDerivative388,hz]
    ext v i j
    change (test (owner i)) (physicalMixedRestoreDerivative388 mark F L₀ J (gale v,0) (cells i)) j = 0
    rw [hR]
    simp
  have hRank := physical_restored_high_test_rank390 mark F L₀ J hJ cells owner test ht
  apply core_fan_test_rank_obstruction378 hw hwL hg hE hFee R motion aux flag G hVert
    dg chart hFlag hActual hCharge hSpace
  rw [hRank,hCell]
  exact fan_high_net_cost277 (by omega : w+1≤L a b) hk

#print axioms physical_high_charged_seed393
end
end RectangularH3.FortyEight.SmallWide
