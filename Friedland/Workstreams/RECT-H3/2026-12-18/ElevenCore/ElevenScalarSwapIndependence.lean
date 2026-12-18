import ElevenScalarRootSwap

namespace RectangularH3.ElevenCore
open scoped BigOperators

/-- The cross evaluations isolate every swapped product. A further
functional detecting the original product completes independence. -/
theorem scalar_swap_independence
    {W J : Type*} [AddCommGroup W] [Module ℂ W]
    [Fintype J] [DecidableEq J]
    (v₀ : W) (v : J → W) (ev : J → W →ₗ[ℂ] ℂ)
    (h₀ : ∀ j, ev j v₀ = 0)
    (hd : ∀ j, ev j (v j) ≠ 0)
    (ho : ∀ i j, i ≠ j → ev i (v j) = 0)
    (hn : v₀ ≠ 0) :
    LinearIndependent ℂ (Sum.elim (fun _ : Unit => v₀) v) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hz (i : J) : c (Sum.inr i) = 0 := by
    have he := congrArg (ev i) hc
    rw [map_sum] at he
    simp only [map_smul, map_zero, smul_eq_mul] at he
    rw [Fintype.sum_sum_type] at he
    simp only [Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr, h₀,
      mul_zero, zero_add] at he
    rw [Finset.sum_eq_single i] at he
    · exact (mul_eq_zero.mp he).resolve_right (hd i)
    · intro j _ hj
      rw [ho i j (Ne.symm hj), mul_zero]
    · simp
  cases k with
  | inr j => exact hz j
  | inl u =>
    rw [Fintype.sum_sum_type] at hc
    simp [hz] at hc
    exact (smul_eq_zero.mp hc).resolve_right hn

#print axioms scalar_swap_independence
end RectangularH3.ElevenCore
