import Mathlib

namespace Erdos1052AffineSourceCap

/-- Uncompiled arithmetic candidate, not a formalization of the S-unit theorem. -/
theorem prod_add_one_mod_sq (u : ℤ) (js : List ℤ) :
    ∃ z : ℤ, (js.map (fun j => 1 + u*j)).prod = 1 + u*js.sum + u^2*z := by
  induction js with
  | nil => exact ⟨0, by simp⟩
  | cons j js ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z + j*js.sum + u*j*z, ?_⟩
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [hz]
    ring

theorem modulus_divides_sum (u w : ℤ) (js : List ℤ) (hu : u ≠ 0)
    (h : (js.map (fun j => 1 + u*j)).prod = 1 + u^2*w) : u ∣ js.sum := by
  obtain ⟨z, hz⟩ := prod_add_one_mod_sq u js
  refine ⟨w-z, ?_⟩
  have he : 1 + u*js.sum + u^2*z = 1 + u^2*w := hz.symm.trans h
  have hh : u * (js.sum - u*(w-z)) = 0 := by
    linear_combination he
  rcases mul_eq_zero.mp hh with h0 | h0
  · exact (hu h0).elim
  · exact sub_eq_zero.mp h0

#print axioms prod_add_one_mod_sq
#print axioms modulus_divides_sum
end Erdos1052AffineSourceCap
