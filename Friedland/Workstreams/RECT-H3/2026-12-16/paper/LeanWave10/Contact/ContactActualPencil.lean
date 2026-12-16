import ContactTangentSections

namespace RectangularH3.Contact
open Polynomial
variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V]
  [DecidableEq J] [Fintype J]

noncomputable def contactPencil (S : Submodule K V) (D : V →ₗ[K] V)
    (q : V →ₗ[K] (I → K)) (e : S ≃ₗ[K] (J → K)) : Matrix I J K[X] :=
  fun i j =>
    C (q (e.symm (Pi.single j 1)).val i) +
      X * C (q (D (e.symm (Pi.single j 1)).val) i)

theorem contactPencil_value (S : Submodule K V) (D : V →ₗ[K] V)
    (q : V →ₗ[K] (I → K)) (e : S ≃ₗ[K] (J → K)) (x : S) :
    (evalMatrix 0 (contactPencil S D q e)).mulVec (e x) = q x.val := by
  classical
  have he : e x = ∑ j, (e x j) • Pi.single j 1 := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply, mul_ite]
  let L : (J → K) →ₗ[K] (I → K) := q.comp (S.subtype.comp e.symm.toLinearMap)
  have h := congrArg L he
  simp only [map_sum,map_smul] at h
  have hxe : L (e x) = q x.val := by simp [L]
  rw [← hxe,h]
  funext i
  simp only [Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp [contactPencil,Matrix.map_apply,L]
  exact mul_comm _ _

theorem contactPencil_velocity (S : Submodule K V) (D : V →ₗ[K] V)
    (q : V →ₗ[K] (I → K)) (e : S ≃ₗ[K] (J → K)) (x : S) :
    (jetMatrix 0 (contactPencil S D q e)).mulVec (e x) = q (D x.val) := by
  classical
  have he : e x = ∑ j, (e x j) • Pi.single j 1 := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply, mul_ite]
  let L : (J → K) →ₗ[K] (I → K) := q.comp (D.comp (S.subtype.comp e.symm.toLinearMap))
  have h := congrArg L he
  simp only [map_sum,map_smul] at h
  have hxe : L (e x) = q (D x.val) := by simp [L]
  rw [← hxe,h]
  funext i
  simp only [Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp [contactPencil,Matrix.map_apply,L,derivative_add,derivative_mul,derivative_X,derivative_C]
  exact mul_comm _ _

#print axioms contactPencil_velocity

omit [DecidableEq J] [Fintype J] in
/-- First-order sections directly from the tangent equations for the
canonical pencil of the graph motion. No value/velocity chart data
or actual arc in the incidence is supplied. -/
theorem sections_of_contact_pencil
    {H U W : Type*} [Fintype H] [Fintype W] [DecidableEq H] [DecidableEq W]
    (S T : Submodule K V) (D : V →ₗ[K] V)
    (q : V →ₗ[K] (H ⊕ U → K)) (hq : LinearMap.ker q = T)
    (e : S ≃ₗ[K] (H ⊕ W → K))
    (hp : (contactPencil S D q e).toBlocks₁₁.det.eval 0 ≠ 0)
    (hval : ∀ i j, (pivotBorder (contactPencil S D q e).toBlocks₁₁
      (contactPencil S D q e).toBlocks₁₂ (contactPencil S D q e).toBlocks₂₁
      (contactPencil S D q e).toBlocks₂₂ i j).eval 0 = 0)
    (hderiv : ∀ i j, (pivotBorder (contactPencil S D q e).toBlocks₁₁
      (contactPencil S D q e).toBlocks₁₂ (contactPencil S D q e).toBlocks₂₁
      (contactPencil S D q e).toBlocks₂₂ i j).derivative.eval 0 = 0) :
    ∀ x ∈ S ⊓ T, ∃ y ∈ T, y - D x ∈ S := by
  let M := contactPencil S D q e
  apply moving_intersection_section_from_tangent_minors S T D q hq e 0
    M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ hp hval hderiv
  · rw [Matrix.fromBlocks_toBlocks]
    exact contactPencil_value S D q e
  · rw [Matrix.fromBlocks_toBlocks]
    exact contactPencil_velocity S D q e

#print axioms sections_of_contact_pencil
end RectangularH3.Contact
