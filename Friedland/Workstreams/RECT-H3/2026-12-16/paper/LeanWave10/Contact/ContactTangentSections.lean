import ContactFirstOrderIncidence

namespace RectangularH3.Contact
open Polynomial
variable {K V H I J : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype H] [DecidableEq H] [Fintype J]

/-- Genuine first-order sections on a polynomial constant-rank chart:
the bordering minors and their first differential vanish at the base point,
and a pivot survives. No polynomial motion curve is required. -/
theorem moving_intersection_section_from_tangent_minors
    (S T : Submodule K V) (D : V →ₗ[K] V)
    (q : V →ₗ[K] (H ⊕ I → K)) (hq : LinearMap.ker q = T)
    (e : S ≃ₗ[K] (H ⊕ J → K)) (t : K)
    (A : Matrix H H K[X]) (B : Matrix H J K[X])
    (C : Matrix I H K[X]) (E : Matrix I J K[X])
    (hd : A.det.eval t ≠ 0)
    (hz : ∀ i j, (pivotBorder A B C E i j).eval t = 0)
    (hj : ∀ i j, (pivotBorder A B C E i j).derivative.eval t = 0)
    (h0 : ∀ x : S, (evalMatrix t (Matrix.fromBlocks A B C E)).mulVec (e x) = q x.val)
    (h1 : ∀ x : S, (jetMatrix t (Matrix.fromBlocks A B C E)).mulVec (e x) = q (D x.val)) :
    ∀ x ∈ S ⊓ T, ∃ y ∈ T, y - D x ∈ S := by
  intro x hx
  let xs : S := ⟨x,hx.1⟩
  have hqx : q x = 0 := LinearMap.mem_ker.mp (hq ▸ hx.2)
  obtain ⟨z,hz'⟩ := tangent_rank_minors_kernel_lift t A B C E hd hz hj (e xs) ((h0 xs).trans hqx)
  obtain ⟨u,rfl⟩ := e.surjective z
  rw [h1 xs,h0 u] at hz'
  refine ⟨D x - u.val, ?_, ?_⟩
  · rw [← hq]
    apply LinearMap.mem_ker.mpr
    rw [map_sub]
    exact sub_eq_zero.mpr hz'
  · have he : D x - u.val - D x = -u.val := by abel
    rw [he]
    exact S.neg_mem u.property

#print axioms moving_intersection_section_from_tangent_minors
end RectangularH3.Contact
