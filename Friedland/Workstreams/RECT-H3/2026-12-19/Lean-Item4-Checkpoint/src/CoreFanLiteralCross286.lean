import CoreFanIndependentCross278

/-! Literal low-contact crosses in selected-first/second mark coordinates. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap
open scoped BigOperators
noncomputable section

variable {K I J U V : Type*} [Field K] [Fintype I] [Fintype J]
  [DecidableEq U] [DecidableEq V]
variable {B : I → Type*} [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)]

/-- Independence in the prequotient physical cell record, including the cells
shared by two arms. The local family consists of actual contact coordinates. -/
theorem core_literal_cross_independent286 (first : I ↪ U) (second : I ↪ V)
    (A : ∀ i, B i →ₗ[K] (U → K)) (C : ∀ i, B i →ₗ[K] (V → K))
    (pair_inj : ∀ i x, A i x = 0 → C i x = 0 → x = 0)
    (second_disjoint : ∀ i x, (∀ v, v ∉ Set.range second → C i x v = 0) → C i x = 0)
    (base : ∀ i, J → B i) (base_ind : ∀ i, LinearIndependent K (base i)) :
    LinearIndependent K (fun ij : I × J ↦ fun u v ↦
      (if first ij.1 = u then C ij.1 (base ij.1 ij.2) v else 0) +
      (if second ij.1 = v then A ij.1 (base ij.1 ij.2) u else 0)) := by
  classical
  let f := fun ij : I × J ↦ fun u v ↦
      (if first ij.1 = u then C ij.1 (base ij.1 ij.2) v else 0) +
      (if second ij.1 = v then A ij.1 (base ij.1 ij.2) u else 0)
  change LinearIndependent K f
  rw [linearIndependent_iff'']
  intro t c htc hz
  have hz' : ∑ ij : I × J, c ij • f ij = 0 := by
    rwa [← Finset.sum_subset (Finset.subset_univ t) (fun x _ hx ↦ by simp [htc x hx])]
  let z := fun i : I ↦ ∑ j : J, c (i,j) • base i j
  obtain ⟨hA,hC⟩ := core_cross_sum_injective278 first second
    (fun i ↦ A i (z i)) (fun i ↦ C i (z i)) (fun i ↦ second_disjoint i (z i)) (by
      intro u v
      have h := congrFun (congrFun hz' u) v
      rw [Fintype.sum_prod_type] at h
      simp only [Pi.zero_apply] at h
      convert h using 1
      simp only [Finset.sum_apply, Pi.smul_apply, f]
      apply Finset.sum_congr rfl
      intro i _
      simp only [z, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
      split_ifs <;> simp [Finset.sum_add_distrib, mul_add])
  rintro ⟨i,j⟩
  exact (linearIndependent_iff'.mp (base_ind i) Finset.univ (fun j ↦ c (i,j))
    (pair_inj i (z i) (congrFun hA i) (congrFun hC i))) j (Finset.mem_univ j)

#print axioms core_literal_cross_independent286
end
end RectangularH3.FortyEight.SmallWide
