import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace RectangularH3.FortyEight.SmallWide

/-- A pair velocity whose product derivative is its own radial lies in the
two original scaling lines. No affine normalization is needed. -/
theorem pair_radial_gauge461 {A B : Type*}
    (x u : A → ℂ) (y v : B → ℂ) (i : A) (j : B)
    (hx : x i ≠ 0) (hy : y j ≠ 0) (k : ℂ)
    (h : ∀ a b, u a * y b + x a * v b = k * (x a * y b)) :
    ∃ α β : ℂ, (∀ a, u a = α * x a) ∧ (∀ b, v b = β * y b) ∧ α+β=k := by
  let α := u i / x i
  let β := v j / y j
  have hα : α*x i=u i := div_mul_cancel₀ _ hx
  have hβ : β*y j=v j := div_mul_cancel₀ _ hy
  have hsum : (α+β)*(x i*y j)=k*(x i*y j) := by
    calc
      _ = (α*x i)*y j+x i*(β*y j) := by ring
      _ = _ := by rw [hα,hβ,h]
  have hAB : α+β=k := mul_right_cancel₀ (mul_ne_zero hx hy) hsum
  refine ⟨α,β,?_,?_,hAB⟩
  · intro a
    apply mul_right_cancel₀ hy
    calc
      u a*y j = k*(x a*y j)-x a*v j := eq_sub_of_add_eq (h a j)
      _ = (α*x a)*y j := by rw [← hAB,← hβ]; ring
  · intro b
    apply mul_left_cancel₀ hx
    calc
      x i*v b = k*(x i*y b)-u i*y b := eq_sub_of_add_eq (by rw [add_comm,h])
      _ = x i*(β*y b) := by rw [← hAB,← hα]; ring

#print axioms pair_radial_gauge461
end RectangularH3.FortyEight.SmallWide
