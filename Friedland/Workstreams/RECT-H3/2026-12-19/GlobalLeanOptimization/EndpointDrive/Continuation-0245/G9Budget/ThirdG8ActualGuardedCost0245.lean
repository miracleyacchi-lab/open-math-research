import ThirdG8ActualGuardedBook0134

namespace RectangularH3.ThirdG9
open Matrix
open scoped BigOperators
variable {K I J P C : Type*} [Field K] [Fintype I] [Fintype J]
  [Fintype P] [DecidableEq P] [Fintype C] {s : ℕ}

/-- The actual donor-fibre partition has exactly all the original
radial labels; none is duplicated or dropped by chronological indexing. -/
theorem g8_actual_fibre_lengths_sum0245 (part : ℕ → C) (sel : ℕ → Prop) :
    (∑ b, (g8ActualFibreSelections0134 (s:=s) part sel b).length) = s := by
  classical
  have h := g8_sum_original_block_fibres0027 (fun i : Fin s => part i.val) (fun _ => 1 : Fin s → ℕ)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Fintype.card_fin] at h
  simpa [g8ActualFibreSelections0134] using h

/-- Consume every actual old guarded rank path on the true original
partition to compare the DP lower bound with the actual occupied
chart's ordinary costs. This theorem doesn't add a bridge cost. -/
theorem g8_actual_guarded_cost_total0245
    (M : Matrix I J K) (row : P ↪ I) (col : P ↪ J)
    (hr : M.rank = Fintype.card P) (hP : (M.submatrix row col).det ≠ 0)
    (part : ℕ → C) (sel : ℕ → Prop) (X : Fin s → I → K) (Y : Fin s → J → K)
    (hD : G7OriginalDiagonal M X Y) (hS : G7OriginalBlockStar M part sel X Y)
    (cost : Fin s → ℕ) (h : G8GuardedLedger2342 M row col part sel X Y cost) :
    (∑ b, g8RankDP0027 (g8ActualFibreSelections0134 (s:=s) part sel b) (Fintype.card P)) ≤
      ∑ j, cost j := by
  classical
  rw [← g8_sum_original_block_fibres0027 (fun i : Fin s => part i.val) cost]
  apply Finset.sum_le_sum
  intro b _
  obtain ⟨c,hc,hc'⟩ := g8_guarded_actual_book0134 M row col hr hP part sel X Y hD hS cost h b
  exact (g8_dp_le_each_label_path0027 hc).trans hc'

#print axioms g8_actual_fibre_lengths_sum0245
#print axioms g8_actual_guarded_cost_total0245
end RectangularH3.ThirdG9
