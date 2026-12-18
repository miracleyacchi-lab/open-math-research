import SplitKernel152

open scoped BigOperators

namespace RectangularH3.SmallWide.SplitKernel152

/-- Earlier tails admit mutually isolated actual kernel rows, and subtracting
their contributions leaves exactly the common zero-restriction kernel.
No two rows are selected from incompatible foregrounds. -/
theorem tail_pivot_split {F V E : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype E] [DecidableEq E] (A : V →ₗ[F] (E → F))
    (hA : Function.Surjective A) :
    ∃ piv : E → V,
      (∀ j, A (piv j) = Pi.single j 1) ∧
      ∀ x : V, x - ∑ j : E, (A x j) • piv j ∈ A.ker := by
  classical
  choose piv hp using fun j : E => hA (Pi.single j (1 : F))
  refine ⟨piv, hp, fun x => ?_⟩
  rw [LinearMap.mem_ker, map_sub, map_sum]
  ext i
  simp only [map_smul, hp, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  suffices he : (∑ j : E, (A x j) * (Pi.single j (1 : F) : E → F) i) = A x i by rw [he, sub_self]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne (Ne.symm hji)]
  · simp

#print axioms tail_pivot_split

end RectangularH3.SmallWide.SplitKernel152
