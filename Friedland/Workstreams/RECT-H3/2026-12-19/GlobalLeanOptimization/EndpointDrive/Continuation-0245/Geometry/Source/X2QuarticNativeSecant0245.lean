import X2LiteralCoefficient710203
import CyclicTangentLiteral2258
import Mathlib.Tactic.Ring

namespace RectangularH3.X2
open Matrix G29OneTarget

/-- Section 8.40, at the two original labels of (54). This is an actual
column of the original tangent span for nonzero δ; the same-label case
uses the original first arm with the quartic derivative. -/
theorem quartic_native_secant_0245
    {a b c r : ℕ} {H : Type*}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (z : Fin r → Fin c → ℂ) (p : H → Fin r) (s : H → ℂ)
    (base head dir : Fin a → ℂ) (δ θ : ℂ)
    (hδ : δ ≠ 0) (hs : Function.Injective s)
    (hx : ∀ j i, x (p j) i = base i + δ *
        (s j * head i + θ * (quarticSpeed0203 (s j) * dir i)))
    (j h : H) :
    pureCyclic2258 (fun i => head i + θ * quarticRatio0203 (s j) (s h) * dir i)
       (y (p j)) (z (p h)) ∈ LinearMap.range (tangentMatrix x y z).mulVecLin := by
  classical
  by_cases hj : j = h
  · subst j
    exact first_arm_mem2258 x y z (p h) _
  · have hh : s j ≠ s h := fun e => hj (hs e)
    have hc := native_secant_col_mem2258 x y z (p j) (p h) base head
      (fun i => quarticSpeed0203 (s j) * dir i) (fun i => quarticSpeed0203 (s h) * dir i)
      δ θ (s j) (s h) hδ (sub_ne_zero.mpr hh) (hx j) (hx h)
    have he : (fun i => head i + θ *
        ((quarticSpeed0203 (s j) * dir i - quarticSpeed0203 (s h) * dir i) /
          (s j - s h))) =
        (fun i => head i + θ * quarticRatio0203 (s j) (s h) * dir i) := by
      funext i
      unfold quarticRatio0203
      rw [if_neg hh]
      field_simp
    rwa [he] at hc

#print axioms quartic_native_secant_0245
end RectangularH3.X2
