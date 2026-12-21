import ThirdG8ActualRankSum2342
import ThirdG8ExactBookJoin0027

namespace RectangularH3.ThirdG9
open scoped BigOperators
variable {B : Type*} {s m : ℕ}

/-- No original positions are resampled when replacing one donor block
by consecutive DP indices; an order-preserving enumeration of its
entire fibre reads the same selected-prefix sum. -/
theorem g8_ordered_fibre_prefix_gain0027
    (part : ℕ → B) (sel : ℕ → Prop) (b : B)
    (e : Fin m ≃ {i : Fin s // part i.val=b})
    (he : StrictMono fun j => (e j).val)
    (gain : Fin s → ℕ) (j : Fin m) :
    letI := Classical.propDecidable
    (∑ i : Fin s, if i < (e j).val ∧ part i.val=b ∧ sel i.val then gain i else 0) =
      ∑ i : Fin m, if i<j ∧ sel (e i).val.val then gain (e i).val else 0 := by
  classical
  let w (i : Fin s) := if i < (e j).val ∧ sel i.val then gain i else 0
  trans ∑ i : Fin s, if part i.val=b then w i else 0
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hh : part i.val=b <;> simp [hh,w]
  calc
    _ = ∑ i ∈ Finset.univ.filter (fun i : Fin s => part i.val=b), w i :=
      (Finset.sum_filter ..).symm
    _ = ∑ i : {i : Fin s // part i.val=b}, w i.val :=
      Finset.sum_subtype _ (by intro i; simp) w
    _ = _ := by
      apply Fintype.sum_equiv e.symm
      intro i
      have hi : (e (e.symm i)).val=i.val := congrArg Subtype.val (e.apply_symm_apply i)
      have hlt : i.val < (e j).val ↔ e.symm i < j := by
        simpa only [hi] using (he.lt_iff_lt (a := e.symm i) (b := j))
      simp only [w,hi,hlt]

/-- The exact numeric old-rank input exposed by the already checked
physical prefix lands in this block's actual DP order. -/
theorem g8_original_prefix_to_same_fibre0027 {K P : Type*} [Field K] [Fintype P]
    (part : ℕ → B) (sel : ℕ → Prop) (b : B)
    (e : Fin m ≃ {i : Fin s // part i.val=b})
    (he : StrictMono fun j => (e j).val)
    (u v : Fin s → P → K) (j : Fin m) :
    letI := Classical.propDecidable
    g8ActualPrefixRank2342 part sel u v (e j).val =
      ∑ i : Fin m, if i<j ∧ sel (e i).val.val then
        g8ActualGain2342 part sel u v (e i).val else 0 := by
  classical
  have h := g8_original_prefix_rank_sum2342 part sel u v (e j).val
  try dsimp only at h
  rw [h,(e j).property]
  exact g8_ordered_fibre_prefix_gain0027 part sel b e he
    (g8ActualGain2342 part sel u v) j

#print axioms g8_ordered_fibre_prefix_gain0027
#print axioms g8_original_prefix_to_same_fibre0027
end RectangularH3.ThirdG9
