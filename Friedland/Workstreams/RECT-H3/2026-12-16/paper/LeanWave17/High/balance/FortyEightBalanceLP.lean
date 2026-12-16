import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact
import FortyEightUniform

/-! Finite balancing without finding a matrix square root. The feasible
logarithms of scaled minors form an affine subspace. Maximize their sum
subject to every logarithm being nonpositive. A single feasible score
bounds all coordinates on the portion that can improve it. -/
namespace RectangularH3.FortyEight
open Module
variable {I : Type*} [Fintype I]

theorem closed_real_plane (U : Submodule ℝ (I → ℝ)) :
    IsClosed (U : Set (I → ℝ)) := by
  obtain ⟨V,hv⟩ := U.exists_isCompl
  let p := V.projection U hv.symm
  have he : (U : Set (I → ℝ)) = {x | p x = 0} := by
    ext x
    change x ∈ U ↔ p x = 0
    rw [← LinearMap.mem_ker]
    exact Iff.of_eq (congrArg (fun W : Submodule ℝ (I → ℝ) => x ∈ W)
      (Submodule.ker_projection hv.symm).symm)
  rw [he]
  exact isClosed_eq p.continuous_on_pi continuous_const

theorem log_maximum (U : Submodule ℝ (I → ℝ)) (w u : I → ℝ)
    (hm : u - w ∈ U) (hu : ∀ i, u i ≤ 0) :
    ∃ v : I → ℝ, v - w ∈ U ∧ (∀ i, v i ≤ 0) ∧
      ∀ v' : I → ℝ, v' - w ∈ U → (∀ i, v' i ≤ 0) → ∑ i, v' i ≤ ∑ i, v i := by
  let B : Set (I → ℝ) := {z | ∀ i, z i ∈ Set.Icc (∑ j, u j) 0}
  let C : Set (I → ℝ) := {z | z - w ∈ U}
  have hb : IsCompact B := isCompact_pi_infinite fun _ => isCompact_Icc
  have hc : IsClosed C :=
    (closed_real_plane U).preimage (continuous_id.sub continuous_const)
  have hcoord (v : I → ℝ) (hv : ∀ i, v i ≤ 0) (hle : ∑ i, u i ≤ ∑ i, v i) : v ∈ B := by
    intro i
    refine ⟨hle.trans ?_,hv i⟩
    have h := Finset.single_le_sum (f := fun j => -v j)
      (fun j _ => neg_nonneg.mpr (hv j)) (Finset.mem_univ i)
    rwa [Finset.sum_neg_distrib, neg_le_neg_iff] at h
  have hs : Continuous (fun z : I → ℝ => ∑ i, z i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  obtain ⟨v, hv, hmax⟩ := (hb.inter_right hc).exists_isMaxOn
    ⟨u,hcoord u hu le_rfl,hm⟩ hs.continuousOn
  refine ⟨v,hv.2,fun i => (hv.1 i).2,?_⟩
  intro v' hm' hv'
  by_cases h : ∑ i, u i ≤ ∑ i, v' i
  · exact hmax ⟨hcoord v' hv' h,hm'⟩
  exact (le_of_not_ge h).trans (hmax ⟨hcoord u hu le_rfl,hm⟩)

#print axioms closed_real_plane
#print axioms log_maximum
end RectangularH3.FortyEight
