import CoreFanFoldedHigh277
import CoreFanFoldedLow280

/-! The pointwise charge only needs dominance in the tested output
coordinates. Untested record coordinates can be discarded before the
dimension comparison; their contribution cancels on both sides. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
noncomputable section

theorem core_fan_tested_obstruction376
    {a b c w g fee overhead : ℕ}
    (hw : 0<w) (hwL : w<L a b) (hg : 0<g) (hE : w+g≤deficit a b c)
    (hFee : coreFanFee276 a b c w g fee)
    {K U T A X Z Z₀ W : Type*} [Field K]
    [AddCommGroup U] [Module K U]
    [AddCommGroup T] [Module K T] [FiniteDimensional K T]
    [AddCommGroup A] [Module K A]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Z] [Module K Z]
    [AddCommGroup Z₀] [Module K Z₀]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (record : T →ₗ[K] A) (test : A →ₗ[K] W) (motion : X →ₗ[K] W)
    (aux : T →ₗ[K] X) (flagRead : X →ₗ[K] Z)
    (gale : U →ₗ[K] T) (hVertical : (test.comp record).comp gale=0)
    (hRecord : Function.Surjective (test.comp record))
    (dZ : U →ₗ[K] Z₀) (chart : Z₀ ≃ₗ[K] Z)
    (hChart : (flagRead.comp aux).comp gale=chart.toLinearMap.comp dZ)
    (hActual : test.comp record + motion.comp aux=0)
    (hCharge : 1+expected a b c*w ≤ finrank K (LinearMap.range dZ)+c*(w+g))
    (hSpace : finrank K X ≤ (w+g)*(deficit a b c-(w+g))+overhead)
    (hCost : overhead+fee ≤ finrank K W) : CoreFanChargedObstruction206 a b c := by
  let tested := test.comp record
  let real := tested.prod aux
  let constraint := (LinearMap.id : W →ₗ[K] W).coprod motion
  let read := (LinearMap.fst K W X).prod (flagRead.comp (LinearMap.snd K W X))
  have hOnto : Function.Surjective constraint := by
    intro v
    exact ⟨(v,0),by simp [constraint]⟩
  have hInc : constraint.comp real=0 := by
    ext t
    exact LinearMap.congr_fun hActual t
  have hRead : read.comp real=tested.prod (flagRead.comp aux) := by
    ext t <;> rfl
  apply coreFan_obstruction_of_pointwise276 hw hwL hg hE hFee tested (flagRead.comp aux)
    gale hVertical hRecord dZ chart hChart constraint hOnto real hInc read hRead overhead
    hCharge ?_ hCost
  rw [Module.finrank_prod]
  omega

#print axioms core_fan_tested_obstruction376
end
end RectangularH3.FortyEight.SmallWide
