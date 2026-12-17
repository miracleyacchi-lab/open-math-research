import SecondReplay143
namespace RectangularH3.Second
open Matrix
open scoped BigOperators
variable {I J F : Type*} [Fintype J] [DecidableEq I] [Field F]
def recoverPivot [DecidableEq J] (N : Matrix I J F) (free : Finset J) (row : J → I)
    (v : J → F) (j : J) : F :=
  if j ∈ free then v j else -(∑ k ∈ free, N (row j) k * v k)
theorem recoverPivot_eq_of_kernel [DecidableEq J]
    (M : Matrix I J F) (steps : List (I × J × F))
    (hsteps : ∀ op ∈ steps, op.2.2 ≠ 0)
    (free : Finset J) (row : J → I)
    (hrows : ∀ j k, j ∉ free → k ∉ free →
      replayReduced M steps (row j) k = if k = j then 1 else 0)
    (v q : J → F) (hv : M.mulVec v = 0) (hq : ∀ j ∈ free, q j = v j) :
    recoverPivot (replayReduced M steps) free row q = v := by
  classical
  let N := replayReduced M steps
  have hr := (replayReduced_zero_iff M steps hsteps v).mpr hv
  funext j
  by_cases hj : j ∈ free
  · simp [recoverPivot, hj, hq j hj]
  have he : ∀ k, N (row j) k * v k =
      (if k = j then v j else 0) + (if k ∈ free then N (row j) k * v k else 0) := by
    intro k
    by_cases hk : k ∈ free
    · have hkj : k ≠ j := fun he => hj (he ▸ hk)
      simp [hk,hkj]
    · rw [show N (row j) k = _ from hrows j k hj hk]
      by_cases hkj : k = j
      · subst k; simp [hj]
      · simp [hk,hkj]
  have hsum : v j + (∑ k ∈ free, N (row j) k * v k) = 0 := by
    have hs := congrFun hr (row j)
    change ∑ k, N (row j) k * v k = 0 at hs
    calc
      _ = (∑ k : J, ((if k = j then v j else 0) +
          (if k ∈ free then N (row j) k * v k else 0))) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
          ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ k : J, N (row j) k * v k :=
        Finset.sum_congr rfl (fun k _ => (he k).symm)
      _ = 0 := hs
  have hc : (∑ k ∈ free, N (row j) k * q k) = ∑ k ∈ free, N (row j) k * v k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hq k hk]
  change recoverPivot N free row q j = _
  rw [recoverPivot, if_neg hj, hc, eq_neg_of_add_eq_zero_left hsum]
#print axioms recoverPivot_eq_of_kernel
end RectangularH3.Second
