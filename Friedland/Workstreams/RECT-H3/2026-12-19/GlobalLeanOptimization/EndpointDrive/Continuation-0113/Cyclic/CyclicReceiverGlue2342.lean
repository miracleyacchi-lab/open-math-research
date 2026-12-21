import CyclicNativeHeadKernel2342
import CyclicTailZero2342

namespace RectangularH3.G29OneTarget
open MvPolynomial Matrix
open scoped BigOperators TensorProduct

-- Each local span supplies a complete row of the global projected map.
theorem onto_of_supported_rows2342 {F D I : Type*} [Field F] [AddCommGroup D] [Module F D]
    [Fintype I] [DecidableEq I] {Q : I → Type*}
    [∀ i, AddCommGroup (Q i)] [∀ i, Module F (Q i)]
    (f : D →ₗ[F] ∀ i, Q i)
    (h : ∀ i (q : Q i), Pi.single i q ∈ f.range) : Function.Surjective f := by
  rw [← LinearMap.range_eq_top]
  exact eq_top_iff.mpr fun q _ => by
    have hh : ∑ i, Pi.single i (q i) = q := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · exact Pi.single_eq_same j (q j)
      · intro k _ hk
        exact Pi.single_eq_of_ne hk.symm _
      · simp
    rw [← hh]
    exact f.range.sum_mem (fun i _ => h i (q i))

#print axioms onto_of_supported_rows2342
end RectangularH3.G29OneTarget
