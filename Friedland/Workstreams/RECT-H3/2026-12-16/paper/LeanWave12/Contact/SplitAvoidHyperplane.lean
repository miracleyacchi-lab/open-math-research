import SquareHyperplaneFlag

namespace RectangularH3.Contact
open Module
variable {K V : Type*} [Field K] [Infinite K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- One may orient the square owner's residual hyperplane away from
a specified nonzero second residual vector, while keeping both fixed
pieces of the normalization flag. -/
theorem square_rotate_away_residual (R : Submodule K V) (d v : V)
    (α : V →ₗ[K] K) (ha : α d = 0)
    (hr : finrank K R + 1 = finrank K V) (hd : d ∉ R) (hv : v ≠ 0) :
    ∃ e : V ≃ₗ[K] V, e d = d ∧ (∀ x, α (e x) = α x) ∧ v ∉ R.map e.toLinearMap := by
  obtain ⟨f,hf,hR⟩ := normalized_hyperplane_eq R d hr hd
  obtain ⟨g,hg⟩ := Projective.exists_dual_eq_one K hv
  classical
  have ex : ∃ t : K, t ∉ ({0, -(g d)⁻¹} : Finset K) := by
    exact Infinite.exists_notMem_finset _
  obtain ⟨t,ht⟩ := ex
  have ht0 : t ≠ 0 := by intro he; exact ht (by simp [he])
  have ht1 : t ≠ -(g d)⁻¹ := by intro he; exact ht (by simp [he])
  let q := if f v = 0 then f + t • g else f
  have hqd : q d ≠ 0 := by
    by_cases h : f v = 0
    · change (if f v = 0 then f + t • g else f) d ≠ 0
      rw [if_pos h]
      rw [LinearMap.add_apply,LinearMap.smul_apply,hf,smul_eq_mul]
      intro hz
      have hg0 : g d ≠ 0 := by intro he; simp [he] at hz
      apply ht1
      apply mul_right_cancel₀ hg0
      rw [neg_mul,inv_mul_cancel₀ hg0]
      exact eq_neg_of_add_eq_zero_left (by rwa [add_comm]) 
    · simp [q,h,hf]
  have hqv : q v ≠ 0 := by
    by_cases h : f v = 0
    · simp [q,h,hg,ht0]
    · simp [q,h]
  have hs : Function.Surjective q := by
    intro u
    refine ⟨(u / q d) • d,?_⟩
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hqd]
  have hS := LinearMap.finrank_range_add_finrank_ker (K := K) (V := V) (V₂ := K) q
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_self,add_comm] at hS
  obtain ⟨e,he,hae,heq⟩ := square_hyperplane_flag_transitive R (LinearMap.ker q) d α ha hr hS hd hqd
  exact ⟨e,he,hae,by rw [heq]; exact hqv⟩

#print axioms square_rotate_away_residual
end RectangularH3.Contact
