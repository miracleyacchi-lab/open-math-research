import G29OneTargetCoefficient
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace RectangularH3.G29OneTarget
open scoped BigOperators
open LinearMap

/-- Full rank of the complementary minor gives the exact injectivity on
the selected coordinates, without normalizing a kernel basis. -/
theorem kernel_restrict_of_complement_independent {F J V : Type*}
    [Field F] [Fintype J] [AddCommGroup V] [Module F V]
    (T : (J → F) →ₗ[F] V) (S : Finset J) (c : J → V)
    (hread : ∀ a, T a = ∑ j, a j • c j)
    (hminor : LinearIndependent F (fun j : {j : J // j ∉ S} => c j.1)) :
    Function.Injective (fun w : T.ker => fun j : S => w.1 j.1) := by
  classical
  apply kernel_restrict_injective T (↑S)
  intro a hzero hT
  rw [hread] at hT
  have hz : (∑ j : {j : J // j ∉ S}, a j.1 • c j.1) = 0 := by
    rw [← (Finset.univ.filter (fun j => j ∉ S)).sum_subtype
      (fun j => by simp) (fun j => a j • c j), ← hT]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j _ hj
    have hs : j ∈ S := by simpa [Finset.mem_filter] using hj
    simp [hzero j hs]
  have hk := linearIndependent_iff'.mp hminor Finset.univ (fun j => a j.1) hz
  funext j
  by_cases hj : j ∈ S
  · exact hzero j hj
  · exact hk ⟨j,hj⟩ (Finset.mem_univ _)

/-- Each coordinate's desired new image is extendable to one whole donor
map. This is a single-coordinate witness for a chart, not a claim that
the desired image maps for all receiver coordinates coincide. -/
theorem prescribe_independent_coefficients {F I B V : Type*}
    [Field F] [AddCommGroup B] [Module F B] [AddCommGroup V] [Module F V]
    (c : I → B) (h : LinearIndependent F c) (desired : I → V) :
    ∃ L : B →ₗ[F] V, ∀ i, L (c i) = desired i := by
  classical
  let f := Finsupp.linearCombination F c
  obtain ⟨j,hj⟩ := f.exists_leftInverse_of_injective (linearIndependent_iff_ker.mp h)
  refine ⟨(Finsupp.linearCombination F desired).comp j, fun i => ?_⟩
  have hi := LinearMap.congr_fun hj (Finsupp.single i 1)
  have hi' : j (c i) = Finsupp.single i (1 : F) := by
    simpa [f] using hi
  simp [hi']

#print axioms kernel_restrict_of_complement_independent
#print axioms prescribe_independent_coefficients
end RectangularH3.G29OneTarget
