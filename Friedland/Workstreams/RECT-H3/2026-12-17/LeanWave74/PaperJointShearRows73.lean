import PaperJointShear73
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Pi

open scoped BigOperators
namespace RectangularH3.Paper
section
variable {K I Y S D : Type*} [Field K] [Fintype I] [DecidableEq I]
  [AddCommGroup Y] [Module K Y] [AddCommGroup S] [Module K S]
  [AddCommGroup D] [Module K D] [Module.Projective K D]

theorem exists_joint_row_correction73 (H : I → Submodule K S) (ψ : S →ₗ[K] D)
    (ζ : (I → Y) →ₗ[K] D)
    (hs : ∀ i, Function.Surjective (ψ.comp (H i).subtype)) :
    ∃ J : (I → Y) →ₗ[K] S, ψ.comp J = ζ ∧
      ∀ i (y : Y), J (Pi.single i y) ∈ H i := by
  choose r hr using fun i =>
    (ψ.comp (H i).subtype).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (hs i))
  let J₀ (i : I) : Y →ₗ[K] S :=
    (H i).subtype.comp ((r i).comp (ζ.comp (LinearMap.single K (fun _ : I => Y) i)))
  let J : (I → Y) →ₗ[K] S := ∑ i : I, (J₀ i).comp (LinearMap.proj i)
  have hj (i : I) (y : Y) : ψ (J₀ i y) = ζ (Pi.single i y) :=
    LinearMap.congr_fun (hr i) (ζ (Pi.single i y))
  refine ⟨J, ?_, ?_⟩
  · apply LinearMap.ext
    intro u
    change ψ (J u) = ζ u
    simp only [J, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum, hj]
    rw [← map_sum, LinearMap.sum_single_apply]
  · intro i y
    have he : J (Pi.single i y) = J₀ i y := by
      simp only [J,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same]
      · intro j _ hj'
        rw [Pi.single_eq_of_ne hj',map_zero]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    rw [he]
    exact (r i (ζ (Pi.single i y))).property

end
#print axioms exists_joint_row_correction73
end RectangularH3.Paper
