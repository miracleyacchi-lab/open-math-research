import SecondCoreMany88

/-! A single extra-row eigenvector produces the actual sparse rank-one
row triple in the multi-row kernel. No choices of conflicting axes. -/
namespace RectangularH3.SecondCore87
open scoped BigOperators
variable {K Y D J : Type*} [Field K] [Fintype J] [DecidableEq J]
  [AddCommGroup Y] [Module K Y] [AddCommGroup D] [Module K D]

theorem many_eigen_radial88 (A : Y →ₗ[K] Y) (P : Y →ₗ[K] D)
    (C : J → Y →ₗ[K] Y) (agree : ∀ v : Y, P v = 0 → A v = v)
    (k : J) (lam : K) (w : Y) (eig : C k w - A w = lam • w) :
    manyCore88 A P C (-(lam • w)) (-w) (fun j => if j=k then w else 0) = 0 := by
  apply (many_core_kernel88 A P C agree _ _ _).2
  refine ⟨0,?_,?_⟩
  · simp
  · have hsum : (∑ j, (C j (if j=k then w else 0) - A (if j=k then w else 0))) =
        C k w - A w := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ h
        simp [h]
      · simp
    simp only [Submodule.coe_zero,neg_zero,zero_sub]
    rw [hsum,eig]

#print axioms many_eigen_radial88
end RectangularH3.SecondCore87
