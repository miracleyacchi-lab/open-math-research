import CoreFanTestedCharge376

namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
noncomputable section
variable {K U T Z Z₀ V : Type*} [Field K]
    [AddCommGroup U] [Module K U]
    [AddCommGroup T] [Module K T] [FiniteDimensional K T]
    [AddCommGroup Z] [Module K Z]
    [AddCommGroup Z₀] [Module K Z₀]
    [AddCommGroup V] [Module K V]

theorem fan_small_tested_obstruction377
    {a b c w g k : ℕ}
    (hw : 0<w) (hwL : w<L a b) (hg : 0<g) (hE : w+g≤deficit a b c)
    (hFee : coreFanFee276 a b c w g (k*(L a b-w)*g))
    {D : Type*} [AddCommGroup D] [Module K D]
    (cross : Fin k × Fin (L a b-w) → D)
    (test : Fin k → V →ₗ[K] (Fin (w+g) → K))
    (motion : FanSmallFlagCoords280 K k (L a b) (deficit a b c) w g →ₗ[K]
      (Fin k × Fin (L a b-w) → Fin (w+g) → K))
    (record : T →ₗ[K] (D →ₗ[K] V))
    (aux : T →ₗ[K] FanSmallFlagCoords280 K k (L a b) (deficit a b c) w g)
    (flagRead : FanSmallFlagCoords280 K k (L a b) (deficit a b c) w g →ₗ[K] Z)
    (gale : U →ₗ[K] T) (hVertical : ((coreSmallEval278 cross test).comp record).comp gale=0)
    (hRecord : Function.Surjective ((coreSmallEval278 cross test).comp record))
    (dZ : U →ₗ[K] Z₀) (chart : Z₀ ≃ₗ[K] Z)
    (hChart : (flagRead.comp aux).comp gale=chart.toLinearMap.comp dZ)
    (hActual : (coreSmallEval278 cross test).comp record+motion.comp aux=0)
    (hCharge : 1+expected a b c*w ≤ finrank K (LinearMap.range dZ)+c*(w+g)) :
    CoreFanChargedObstruction206 a b c := by
  apply core_fan_tested_obstruction376 (overhead:=k*(L a b-w)*w)
    hw hwL hg hE hFee record (coreSmallEval278 cross test) motion
    aux flagRead gale hVertical hRecord dZ chart hChart hActual hCharge
  · rw [fan_small_coords_count280]
  · rw [fan_small_net_cost280,Module.finrank_pi_fintype]
    simp

theorem fan_high_tested_obstruction377
    {a b c w g k : ℕ}
    (hw : 0<w) (hwL : w<L a b) (hg : 0<g) (hE : w+g≤deficit a b c)
    (hk : k≤L a b-w)
    (hFee : coreFanFee276 a b c w g (k*(L a b-w-k+1)*g))
    {I H : Type*} [Fintype I]
    (hCell : Fintype.card I=k*(L a b-k+1))
    (owner : I → H) (test : H → V →ₗ[K] (Fin g → K))
    (motion : FanFlagCoords277 K k w g (deficit a b c) →ₗ[K] (I → Fin g → K))
    (record : T →ₗ[K] (I → V))
    (aux : T →ₗ[K] FanFlagCoords277 K k w g (deficit a b c))
    (flagRead : FanFlagCoords277 K k w g (deficit a b c) →ₗ[K] Z)
    (gale : U →ₗ[K] T) (hVertical : ((coreCellEval275 owner test).comp record).comp gale=0)
    (hRecord : Function.Surjective ((coreCellEval275 owner test).comp record))
    (dZ : U →ₗ[K] Z₀) (chart : Z₀ ≃ₗ[K] Z)
    (hChart : (flagRead.comp aux).comp gale=chart.toLinearMap.comp dZ)
    (hActual : (coreCellEval275 owner test).comp record+motion.comp aux=0)
    (hCharge : 1+expected a b c*w ≤ finrank K (LinearMap.range dZ)+c*(w+g)) :
    CoreFanChargedObstruction206 a b c := by
  apply core_fan_tested_obstruction376 (overhead:=k*w*g)
    hw hwL hg hE hFee record (coreCellEval275 owner test) motion
    aux flagRead gale hVertical hRecord dZ chart hChart hActual hCharge
  · rw [fan_flag_coords_finrank277]
  · rw [core_cell_charge_count275,hCell]
    exact fan_high_net_cost277 (by omega : w+1≤L a b) hk

#print axioms fan_small_tested_obstruction377
#print axioms fan_high_tested_obstruction377
end
end RectangularH3.FortyEight.SmallWide
