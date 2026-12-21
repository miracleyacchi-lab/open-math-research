import ThirdG8ActualPrefixSpan2342

namespace RectangularH3.ThirdG9
open Matrix Module
open scoped BigOperators
variable {K P B : Type*} [Field K] [Fintype P] {s : ℕ}

/-- Actual predecessor ranks are the sum of actual two-axis growth
on the same block. The weighted later count uses exactly these gains. -/
theorem g8_original_prefix_rank_sum2342 (part : ℕ → B) (sel : ℕ → Prop)
    (u v : Fin s → P → K) (i : Fin s) :
    let Dec := Classical.propDecidable
    g8ActualPrefixRank2342 part sel u v i =
      ∑ j, @ite ℕ (j < i ∧ part j.val = part i.val ∧ sel j.val)
        (Dec _) (g8ActualGain2342 part sel u v j) 0 := by
  classical
  dsimp only
  let mask : Fin s → Prop := g8BlockMask2342 part sel (part i.val)
  let f (j : ℕ) := g7OriginalRankIncrement (K := K) mask u j +
    g7OriginalRankIncrement (K := K) mask v j
  change finrank K (g7OriginalCentreSpan mask u i.val) +
    finrank K (g7OriginalCentreSpan mask v i.val) = _
  rw [g7_original_rank_path_sum mask u i.val (Nat.le_of_lt i.isLt),
    g7_original_rank_path_sum mask v i.val (Nat.le_of_lt i.isLt),← Finset.sum_add_distrib]
  change (∑ j ∈ Finset.range i.val, f j) = _
  have hexpand : (∑ j ∈ Finset.range i.val, f j) =
      ∑ j ∈ Finset.range s, if j < i.val then f j else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [hexpand,Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  have hs : j < s := Finset.mem_range.mp hj
  by_cases hji : j < i.val
  · simp only [if_pos hji]
    by_cases hp : part j = part i.val
    · by_cases hh : sel j
      · simp [f,g7OriginalRankIncrement,dif_pos hs,mask,g8BlockMask2342,hji,hp,hh,g8ActualGain2342,Fin.lt_def]
      · simp [f,g7OriginalRankIncrement,dif_pos hs,mask,g8BlockMask2342,hji,hp,hh,Fin.lt_def]
    · simp [f,g7OriginalRankIncrement,dif_pos hs,mask,g8BlockMask2342,hji,hp,Fin.lt_def]
  · simp [hji,Fin.lt_def]

#print axioms g8_original_prefix_rank_sum2342
end RectangularH3.ThirdG9
