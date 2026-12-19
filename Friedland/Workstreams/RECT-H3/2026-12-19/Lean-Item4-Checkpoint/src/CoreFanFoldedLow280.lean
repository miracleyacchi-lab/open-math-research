import CoreFanIndependentCross278
import CoreFanChargeBridge276
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The small contact branch charges a full d-dimensional annihilator
test on k independent physical u-planes. Subtracting their graph
coordinates leaves the exact k*u*g fee, on the same tangent data. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
noncomputable section

abbrev FanSmallFlagCoords280 (K : Type*) (k l E w g : ℕ) :=
  (Fin (E-(w+g)) → Fin (w+g) → K) × (Fin k → Fin (l-w) → Fin w → K)

theorem fan_small_coords_count280 {K : Type*} [Field K] (k l E w g : ℕ) :
    finrank K (FanSmallFlagCoords280 K k l E w g) =
      (w+g)*(E-(w+g))+k*(l-w)*w := by
  classical
  unfold FanSmallFlagCoords280
  rw [Module.finrank_prod]
  repeat rw [Module.finrank_pi_fintype]
  simp
  ring

theorem fan_small_net_cost280 (k l w g : ℕ) :
    k*(l-w)*w+k*(l-w)*g=k*(l-w)*(w+g) := by ring

theorem fan_small_obstruction280
    {a b c w g k : ℕ}
    (hw : 0<w) (hwL : w<L a b) (hg : 0<g) (hE : w+g≤deficit a b c)
    (hFee : coreFanFee276 a b c w g (k*(L a b-w)*g))
    {K U T Z Z₀ D V : Type*} [Field K]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup U] [Module K U]
    [AddCommGroup T] [Module K T] [FiniteDimensional K T]
    [AddCommGroup Z] [Module K Z] [AddCommGroup Z₀] [Module K Z₀]
    (cross : Fin k × Fin (L a b-w) → D) (hCross : LinearIndependent K cross)
    (test : Fin k → V →ₗ[K] (Fin (w+g) → K))
    (hTest : ∀ i, Function.Surjective (test i))
    (motion : FanSmallFlagCoords280 K k (L a b) (deficit a b c) w g →ₗ[K]
      (Fin k × Fin (L a b-w) → Fin (w+g) → K))
    (record : T →ₗ[K] (D →ₗ[K] V)) (flag : T →ₗ[K] Z)
    (gale : U →ₗ[K] T) (vertical : record.comp gale=0)
    (hRecord : Function.Surjective record)
    (dZ : U →ₗ[K] Z₀) (chart : Z₀ ≃ₗ[K] Z)
    (hChart : flag.comp gale=chart.toLinearMap.comp dZ)
    (actual : T →ₗ[K] ((D →ₗ[K] V) × FanSmallFlagCoords280 K k (L a b) (deficit a b c) w g))
    (hActual : ((coreSmallEval278 cross test).coprod motion).comp actual=0)
    (forget : ((D →ₗ[K] V) × FanSmallFlagCoords280 K k (L a b) (deficit a b c) w g) →ₗ[K]
      (D →ₗ[K] V) × Z)
    (hForget : forget.comp actual=record.prod flag)
    (hCharge : 1+expected a b c*w ≤ finrank K (LinearMap.range dZ)+c*(w+g)) :
    CoreFanChargedObstruction206 a b c := by
  have hOnto : Function.Surjective ((coreSmallEval278 cross test).coprod motion) := by
    intro y
    obtain ⟨u,hu⟩ := core_small_eval_onto278 cross hCross test hTest y
    exact ⟨(u,0),by simpa using hu⟩
  apply coreFan_obstruction_of_pointwise276 hw hwL hg hE hFee record flag gale vertical hRecord
    dZ chart hChart _ hOnto actual hActual forget hForget (k*(L a b-w)*w) hCharge
  · rw [Module.finrank_prod,fan_small_coords_count280,Nat.add_assoc]
  · rw [fan_small_net_cost280,Module.finrank_pi_fintype]
    simp

#print axioms fan_small_obstruction280
end
end RectangularH3.FortyEight.SmallWide
