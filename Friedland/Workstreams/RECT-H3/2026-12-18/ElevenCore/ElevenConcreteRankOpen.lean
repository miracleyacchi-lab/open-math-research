import ElevenRadialOpenNeighborhood

namespace RectangularH3.ElevenCore
open scoped Topology

/-- A fixed right inverse at the base point supplies an explicit
square determinant controlling surjectivity nearby. -/
theorem matrix_surjective_neighborhood
    {U : Type*} [TopologicalSpace U] {m n : ℕ}
    (u₀ : U) (A : U → Matrix (Fin m) (Fin n) ℂ)
    (R : Matrix (Fin n) (Fin m) ℂ)
    (hA : Continuous A) (hR : A u₀ * R = 1) :
    {u | Function.Surjective (A u).mulVec} ∈ 𝓝 u₀ := by
  have hc : Continuous (fun u => (A u * R).det) :=
    continuous_id.matrix_det.comp (hA.mul continuous_const)
  have hn : (A u₀ * R).det ≠ 0 := by rw [hR]; simp
  have ho : IsOpen {u | (A u * R).det ≠ 0} :=
    isOpen_ne hc continuous_const
  apply Filter.mem_of_superset (ho.mem_nhds hn)
  intro u hu z
  let M := A u * R
  have hd : IsUnit M.det := isUnit_iff_ne_zero.mpr hu
  refine ⟨R.mulVec (M⁻¹.mulVec z), ?_⟩
  rw [Matrix.mulVec_mulVec]
  change M.mulVec (M⁻¹.mulVec z) = z
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hd, Matrix.one_mulVec]

/-- A fixed left inverse supplies the corresponding open injectivity
condition for the radial generator matrix and marked frames. -/
theorem matrix_injective_neighborhood
    {U : Type*} [TopologicalSpace U] {m n : ℕ}
    (u₀ : U) (A : U → Matrix (Fin m) (Fin n) ℂ)
    (R : Matrix (Fin n) (Fin m) ℂ)
    (hA : Continuous A) (hR : R * A u₀ = 1) :
    {u | Function.Injective (A u).mulVec} ∈ 𝓝 u₀ := by
  have hc : Continuous (fun u => (R * A u).det) :=
    continuous_id.matrix_det.comp (continuous_const.mul hA)
  have hn : (R * A u₀).det ≠ 0 := by rw [hR]; simp
  have ho : IsOpen {u | (R * A u).det ≠ 0} :=
    isOpen_ne hc continuous_const
  apply Filter.mem_of_superset (ho.mem_nhds hn)
  intro u hu a b hab
  let M := R * A u
  have hd : IsUnit M.det := isUnit_iff_ne_zero.mpr hu
  have he : M.mulVec a = M.mulVec b := by
    simpa only [M, Matrix.mulVec_mulVec] using congrArg R.mulVec hab
  have he' := congrArg M⁻¹.mulVec he
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hd,
    Matrix.one_mulVec] using he'

#print axioms matrix_surjective_neighborhood
#print axioms matrix_injective_neighborhood
end RectangularH3.ElevenCore
