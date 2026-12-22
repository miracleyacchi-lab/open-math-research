import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Fintype.BigOperators

namespace RectangularH3.X2
open scoped BigOperators

/-- Exact reciprocal coefficients on actual basic slots, zero on extra slots.
The caller supplies membership of this same linear combination in Out. -/
theorem short_physical_star_kill_literal0013
    {K B E H U : Type*} [Field K] [Fintype B] [Fintype E]
    [AddCommGroup H] [Module K H] [AddCommGroup U] [Module K U]
    (P : H →ₗ[K] U) (O : Submodule K H) (hO : O ≤ LinearMap.ker P)
    (Y : B⊕E → H) (s : B⊕E → K) (star : E) (w : B→K)
    (hstar : Fintype.linearCombination K Y
      (Sum.elim (fun j => (s (.inl j)-s (.inr star))⁻¹*w j) (fun _ => 0)) ∈ O) :
    (∑ j, (w j * (s (.inl j)-s (.inr star))⁻¹) • P (Y (.inl j))) = 0 := by
  have hp := hO hstar
  change P (Fintype.linearCombination K Y
      (Sum.elim (fun j => (s (.inl j)-s (.inr star))⁻¹*w j) (fun _ => 0))) = 0 at hp
  rw [Fintype.linearCombination_apply, map_sum, Fintype.sum_sum_type] at hp
  simpa only [map_smul,Sum.elim_inl,Sum.elim_inr,zero_smul,map_zero,
    Finset.sum_const_zero,add_zero,mul_comm] using hp

#print axioms short_physical_star_kill_literal0013
end RectangularH3.X2
