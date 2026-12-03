import Mathlib

/- Elementary candidate only; uncompiled, no axiom audit in this environment. -/
namespace Erdos1052EvenRun

theorem normalized_update (x y D b c : ℤ)
    (hy : y = 2*x-D*b) : (-c)*y - c*x - D*b*c = -3*c*x := by
  rw [hy]
  ring

theorem zero_carry_even (x y D : ℤ) (hy : y = 2*x) : Even y := by
  exact ⟨x, by omega⟩

#print axioms normalized_update
#print axioms zero_carry_even
end Erdos1052EvenRun
