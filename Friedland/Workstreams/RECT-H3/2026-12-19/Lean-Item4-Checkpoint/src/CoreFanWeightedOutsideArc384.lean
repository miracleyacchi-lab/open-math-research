import CoreFanWeightedMovingRadial380
import CoreFanLiteralRankOpen294

namespace RectangularH3.FortyEight.SmallWide
open Polynomial
open scoped Polynomial
noncomputable section
variable {a b c r : ℕ} {J : Type*}

def fanWeightedOutsideArc384 (x : Arm293 a b c r ⊕ J → ℂ)
    (o : Fin r) (v : Fin b → ℂ) : Arm293 a b c r ⊕ J → ℂ[X] :=
  fun k => match k with
  | .inl (i,.inr (.inl j)) => C (x k) + if i=o then X * C (v j) else 0
  | _ => C (x k)

theorem fan_weighted_outside_arc_base384 (x : Arm293 a b c r ⊕ J → ℂ)
    (o : Fin r) (v : Fin b → ℂ) :
    (fun k => (fanWeightedOutsideArc384 x o v k).eval 0)=x := by
  funext k
  rcases k with ⟨i,j⟩ | j
  · rcases j with j | (j|j) <;> simp [fanWeightedOutsideArc384,apply_ite]
  · simp [fanWeightedOutsideArc384]

theorem fan_weighted_outside_arc_radial384 (x : Arm293 a b c r ⊕ J → ℂ)
    (o i : Fin r) (v : Fin b → ℂ) (p : Fin a × Fin b) :
    ((fanWeightedOutsideArc384 x o v (.inl (i,.inl p.1))) *
      (fanWeightedOutsideArc384 x o v (.inl (i,.inr (.inl p.2))))).coeff 1 =
        if i=o then x (.inl (i,.inl p.1))*v p.2 else 0 := by
  by_cases h : i=o <;>
    simp [fanWeightedOutsideArc384,h,mul_add,Polynomial.coeff_add,Polynomial.coeff_C_mul]

#print axioms fan_weighted_outside_arc_base384
#print axioms fan_weighted_outside_arc_radial384
end
end RectangularH3.FortyEight.SmallWide
