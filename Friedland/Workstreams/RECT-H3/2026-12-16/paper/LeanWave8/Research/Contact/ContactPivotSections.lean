import ContactPivotPolynomial

namespace RectangularH3.Contact
open Polynomial
variable {K V I J H : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype J] [Fintype H]

/-- The zero-order kernel M(0) is the marked intersection S∩T; the
first-order derivative is the quotient of the contact graph velocity.
A validated polynomial pivot factorization therefore gives the actual
first-order section required by projected_record_fixed_motion. -/
theorem section_of_polynomial_pivot (S T : Submodule K V)
    (D : V →ₗ[K] V) (q : V →ₗ[K] (I → K)) (hq : LinearMap.ker q = T)
    (e : S ≃ₗ[K] (J → K)) (t : K) (M : Matrix I J K[X]) (d : K[X])
    (L : Matrix I H K[X]) (R : Matrix H J K[X])
    (hd : d.eval t ≠ 0) (hchart : d • M = L * R)
    (hL : Function.Injective (evalMatrix t L).mulVec)
    (hR : Function.Surjective (evalMatrix t R).mulVec)
    (h0 : ∀ x : S, (evalMatrix t M).mulVec (e x) = q x.val)
    (h1 : ∀ x : S, (jetMatrix t M).mulVec (e x) = q (D x.val)) :
    ∀ x ∈ S ⊓ T, ∃ y ∈ T, y - D x ∈ S := by
  intro x hx
  let xs : S := ⟨x,hx.1⟩
  have hqx : q x = 0 := LinearMap.mem_ker.mp (hq ▸ hx.2)
  obtain ⟨z,hz⟩ := polynomial_chart_kernel_lift t M d L R hd hchart hL hR
    (e xs) ((h0 xs).trans hqx)
  obtain ⟨u,rfl⟩ := e.surjective z
  rw [h1 xs,h0 u] at hz
  refine ⟨D x - u.val, ?_, ?_⟩
  · rw [← hq]
    apply LinearMap.mem_ker.mpr
    rw [map_sub]
    exact sub_eq_zero.mpr hz
  · have he : D x - u.val - D x = -u.val := by abel
    rw [he]
    exact S.neg_mem u.property

#print axioms section_of_polynomial_pivot
end RectangularH3.Contact
