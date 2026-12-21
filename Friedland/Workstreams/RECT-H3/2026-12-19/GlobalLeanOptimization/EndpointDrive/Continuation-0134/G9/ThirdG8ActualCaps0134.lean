import ThirdG8ActualPrefixSpan2342
import Mathlib.LinearAlgebra.Matrix.Rank

namespace RectangularH3.ThirdG9
open Matrix Module
variable {K I J P C : Type*} [Field K] [Fintype I] [Fintype J] [Fintype P]
  [DecidableEq P] {s : ℕ}

/-- Original selected stars and diagonal make the two actual projected
prefix subspaces orthogonal, with the same genuine pivot. Their sum of
ranks is bounded by the form rank, including a prefix ending at a
selected current label. -/
theorem actual_g8_both_prefix_rank_cap0134
    (M : Matrix I J K) (row : P ↪ I) (col : P ↪ J)
    (hr : M.rank = Fintype.card P) (hP : (M.submatrix row col).det ≠ 0)
    (part : ℕ → C) (sel : ℕ → Prop) (X : Fin s → I → K) (Y : Fin s → J → K)
    (hD : G7OriginalDiagonal M X Y) (hS : G7OriginalBlockStar M part sel X Y)
    (i : Fin s) (n : ℕ) :
    let u := fun j => donorFirstCoords M col (X j)
    let v := fun j => donorSecondCoords M row col (Y j)
    let keep := g8BlockMask2342 part sel (part i.val)
    finrank K (g7OriginalCentreSpan (K := K) keep u n) +
      finrank K (g7OriginalCentreSpan (K := K) keep v n) ≤ Fintype.card P := by
  classical
  dsimp only
  let u := fun j => donorFirstCoords M col (X j)
  let v := fun j => donorSecondCoords M row col (Y j)
  let keep : Fin s → Prop := g8BlockMask2342 part sel (part i.val)
  let A := G7BeforeCut keep n
  let L : Matrix P A K := Matrix.of (fun k j => u j.val k)
  let R : Matrix A P K := Matrix.of (fun j k => v j.val k)
  have hRL : R*L=0 := by
    ext j k
    change dotProduct (v j.val) (u k.val) = 0
    rw [dotProduct_comm,← donor_coords_literal_eval M row col hr hP]
    rcases lt_trichotomy k.val j.val with hh | hh | hh
    · exact (hS _ _ hh k.property.2.1 (k.property.2.2.trans j.property.2.2.symm)).1
    · rw [hh]; exact hD _
    · exact (hS _ _ hh j.property.2.1 (j.property.2.2.trans k.property.2.2.symm)).2
  have hC := Matrix.rank_add_rank_le_card_of_mul_eq_zero hRL
  rw [L.rank_eq_finrank_span_cols,R.rank_eq_finrank_span_row,Nat.add_comm] at hC
  exact hC

/-- Physical G8 transitions expose their caps in the precise
chronological inputs required by the indexed DP. -/
theorem actual_g8_dp_caps0134
    (M : Matrix I J K) (row : P ↪ I) (col : P ↪ J)
    (hr : M.rank = Fintype.card P) (hP : (M.submatrix row col).det ≠ 0)
    (part : ℕ → C) (sel : ℕ → Prop) (X : Fin s → I → K) (Y : Fin s → J → K)
    (hD : G7OriginalDiagonal M X Y) (hS : G7OriginalBlockStar M part sel X Y)
    (j : Fin s) :
    let u := fun i => donorFirstCoords M col (X i)
    let v := fun i => donorSecondCoords M row col (Y i)
    g8ActualPrefixRank2342 part sel u v j ≤ Fintype.card P ∧
      (sel j.val → g8ActualPrefixRank2342 part sel u v j +
        g8ActualGain2342 part sel u v j ≤ Fintype.card P) := by
  classical
  dsimp only
  refine ⟨actual_g8_both_prefix_rank_cap0134 M row col hr hP part sel X Y hD hS j j.val,?_⟩
  intro hj
  let u := fun i => donorFirstCoords M col (X i)
  let v := fun i => donorSecondCoords M row col (Y i)
  let keep : Fin s → Prop := g8BlockMask2342 part sel (part j.val)
  have hu := g7_actual_prefix_span_step (K := K) keep u j
  have hv := g7_actual_prefix_span_step (K := K) keep v j
  have hk : keep j := ⟨hj,rfl⟩
  simp only [hk,exists_true_left] at hu hv
  have hC := actual_g8_both_prefix_rank_cap0134 M row col hr hP part sel X Y hD hS j (j.val+1)
  dsimp only at hC
  change finrank K (g7OriginalCentreSpan (K := K) keep u (j.val+1)) +
    finrank K (g7OriginalCentreSpan (K := K) keep v (j.val+1)) ≤ _ at hC
  change finrank K (g7OriginalCentreSpan (K := K) keep u (j.val+1)) =
    finrank K (g7OriginalCentreSpan (K := K) keep u j.val) +
      (if u j ∉ g7OriginalCentreSpan (K := K) keep u j.val then 1 else 0) at hu
  change finrank K (g7OriginalCentreSpan (K := K) keep v (j.val+1)) =
    finrank K (g7OriginalCentreSpan (K := K) keep v j.val) +
      (if v j ∉ g7OriginalCentreSpan (K := K) keep v j.val then 1 else 0) at hv
  rw [hu,hv] at hC
  change finrank K (g7OriginalCentreSpan (K := K) keep u j.val) +
    finrank K (g7OriginalCentreSpan (K := K) keep v j.val) +
      g8ActualGain2342 part sel u v j ≤ _
  unfold g8ActualGain2342
  split_ifs at * <;> omega

#print axioms actual_g8_both_prefix_rank_cap0134
#print axioms actual_g8_dp_caps0134
end RectangularH3.ThirdG9
