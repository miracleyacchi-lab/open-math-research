import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Finset.Max

namespace RectangularH3
open Matrix
open scoped BigOperators

/-- A rectangular R is injective whenever U*R has unit diagonal and
zero entries below it, with respect to an explicit index key.
No strict-upper entries are required. -/
theorem mulVec_injective_of_unit_upper_product1828
    {K I J : Type*} [Ring K] [Fintype I] [Fintype J] [DecidableEq I]
    (key : I → Nat)
    (U : Matrix I J K) (R : Matrix J I K)
    (h : ∀ i j, key j ≤ key i → (U * R) i j = if i = j then 1 else 0) :
    Function.Injective R.mulVec := by
  classical
  intro x y eq
  let z := x-y
  have hr : R.mulVec z = 0 := by
    dsimp only [z]
    rw [Matrix.mulVec_sub, eq, sub_self]
  have hz : (U * R).mulVec z = 0 := by
    rw [← Matrix.mulVec_mulVec, hr, Matrix.mulVec_zero]
  apply sub_eq_zero.mp
  change z = 0
  by_contra bad
  let s : Finset I := Finset.univ.filter (fun i => z i ≠ 0)
  have hs : s.Nonempty := by
    have ex : ∃ i, z i ≠ 0 := by
      by_contra hh
      push Not at hh
      exact bad (funext hh)
    obtain ⟨i, hi⟩ := ex
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨i, hi, hm⟩ := Finset.exists_max_image s key hs
  have hzi : z i ≠ 0 := (Finset.mem_filter.mp hi).2
  have hu (j : I) (hji : j ≠ i) : (U * R) i j * z j = 0 := by
    by_cases zj : z j = 0
    · rw [zj, mul_zero]
    have hj : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, zj⟩
    rw [h i j (hm j hj), if_neg hji.symm, zero_mul]
  have he : (∑ j : I, (U * R) i j * z j) = z i := by
    rw [Fintype.sum_eq_single i hu, h i i le_rfl, if_pos rfl, one_mul]
  have hzi0 := congrFun hz i
  change (∑ j : I, (U * R) i j * z j) = 0 at hzi0
  exact hzi (he.symm.trans hzi0)

#print axioms mulVec_injective_of_unit_upper_product1828
end RectangularH3
