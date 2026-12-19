import CoreFanPointwiseIncidence274
import CoreFanGridTerminal206

/-! The terminal uses integer charges of the actual quotient. Keep
record, flag and vertical Gale maps on one physical tangent space;
the scalar inequality is derived, not supplied as a hypothesis. -/
namespace RectangularH3.FortyEight.SmallWide
open Module LinearMap
noncomputable section

def coreFanFee276 (a b c w g fee : ℕ) : Prop :=
  let l : ℝ := L a b
  let Q : ℝ := (deficit a b c:ℝ)/l
  let u := Q-1
  let U : ℝ := l/((c:ℝ)-l)
  let k : ℝ := (⌈Q+max 0 (U-1)⌉ : ℤ)+2
  let x : ℝ := (w:ℝ)/l
  let y : ℝ := (g:ℝ)/w
  ((u/(1+U)≤y) ∧ (y<u → (u-y)/(1-x)≤U) ∧ k*(l-w)*g≤fee) ∨
    (x≤((a:ℝ)+k-3)/l ∧ 1≤k ∧ 0<(b:ℝ)-k+1 ∧
      ((b:ℝ)-k+1≤l-w) ∧ k*(l-w-k+1)*g≤fee)

theorem coreFan_obstruction_of_pointwise276
    {a b c w g fee : ℕ}
    (hw : 0<w) (hwL : w<L a b) (hg : 0<g) (hE : w+g≤deficit a b c)
    (hFee : coreFanFee276 a b c w g fee)
    {K U T A Z Z₀ C W : Type*} [Field K]
    [AddCommGroup U] [Module K U]
    [AddCommGroup T] [Module K T] [FiniteDimensional K T]
    [AddCommGroup A] [Module K A]
    [AddCommGroup Z] [Module K Z] [AddCommGroup Z₀] [Module K Z₀]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    [AddCommGroup W] [Module K W]
    (record : T →ₗ[K] A) (flag : T →ₗ[K] Z)
    (gale : U →ₗ[K] T) (vertical : record.comp gale=0)
    (hRecord : Function.Surjective record)
    (dZ : U →ₗ[K] Z₀) (chart : Z₀ ≃ₗ[K] Z)
    (hChart : flag.comp gale=chart.toLinearMap.comp dZ)
    (linearize : C →ₗ[K] W) (hConstraints : Function.Surjective linearize)
    (actual : T →ₗ[K] C) (hActual : linearize.comp actual=0)
    (forget : C →ₗ[K] A × Z) (hForget : forget.comp actual=record.prod flag)
    (overhead : ℕ)
    (hCharge : 1+expected a b c*w ≤ finrank K (LinearMap.range dZ)+c*(w+g))
    (hSpace : finrank K C ≤ finrank K A+(w+g)*(deficit a b c-(w+g))+overhead)
    (hCost : overhead+fee ≤ finrank K W) :
    CoreFanChargedObstruction206 a b c := by
  have hBudget := RectangularH3.Projective.higher_pointwise_comparison_of_actual_charge143
    record flag gale vertical hRecord dZ chart hChart linearize hConstraints actual hActual
    forget hForget (expected a b c*w) (c*(w+g))
    ((w+g)*(deficit a b c-(w+g))) overhead fee hCharge hSpace hCost
  exact ⟨w,g,fee,hw,hwL,hg,hE,hBudget,hFee⟩

#print axioms coreFan_obstruction_of_pointwise276
end
end RectangularH3.FortyEight.SmallWide
