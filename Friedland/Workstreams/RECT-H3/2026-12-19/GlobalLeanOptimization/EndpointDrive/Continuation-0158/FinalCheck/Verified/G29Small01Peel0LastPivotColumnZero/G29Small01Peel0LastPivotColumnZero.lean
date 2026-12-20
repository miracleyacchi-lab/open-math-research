import G29Small01Peel0LastPivotColumnRange62
import G29Small01Peel0LastPivotColumnRange126
import G29Small01Peel0LastPivotColumnRange190
import G29Small01Peel0LastPivotColumnRange254
import G29Small01Peel0LastPivotColumnRange318
import G29Small01Peel0LastPivotColumnRange382
import G29Small01Peel0LastPivotColumnRange446
import G29Small01Peel0LastPivotColumnRange510
import G29Small01Peel0LastPivotColumnRange574
import G29Small01Peel0LastPivotColumnRange638
import G29Small01Peel0LastPivotColumnRange702
import G29Small01Peel0LastPivotColumnRange766
import G29Small01Peel0LastPivotColumnRange830
import G29Small01Peel0LastPivotColumnRange894
import G29Small01Peel0LastPivotColumnRange958
import G29Small01Peel0LastPivotColumnRange1022
import G29Small01Peel0LastPivotColumnRange1086
import G29Small01Peel0LastPivotColumn
import G29Small01Tail0

namespace RectangularH3.External.G29.Small01.Bank0
open Matrix RectangularH3.SparsePeeling
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem lastColumn_of_range (lo len : Nat) (hr : checkLastPivotColumnRange lo len = true)
    (i : Fin 1103) (hl : lo ≤ i.val) (hh : i.val < lo+len) :
    bankOrdered i 61 = 0 := by
  have h : i.val-lo < len := by omega
  have he : Fin.ofNat 1103 (lo+(i.val-lo)) = i := by
    apply Fin.ext
    change (lo+(i.val-lo))%1103=i.val
    rw [Nat.add_sub_of_le hl, Nat.mod_eq_of_lt i.isLt]
  change (List.range len).all (fun k => decide (bankOrdered (Fin.ofNat 1103 (lo+k)) 61 = 0)) = true at hr
  have hd := List.all_eq_true.mp hr (i.val-lo) (List.mem_range.mpr h)
  change decide (bankOrdered (Fin.ofNat 1103 (lo+(i.val-lo))) 61 = 0) = true at hd
  rw [he] at hd
  exact of_decide_eq_true hd

theorem actual_last_pivot_column_zero (i : Fin 1103) (hi : 62 ≤ i.val) :
    bankOrdered i 61 = 0 := by
  by_cases h62 : i.val < 126
  · exact lastColumn_of_range 62 64 columnRange62 i (by omega) h62
  by_cases h126 : i.val < 190
  · exact lastColumn_of_range 126 64 columnRange126 i (by omega) h126
  by_cases h190 : i.val < 254
  · exact lastColumn_of_range 190 64 columnRange190 i (by omega) h190
  by_cases h254 : i.val < 318
  · exact lastColumn_of_range 254 64 columnRange254 i (by omega) h254
  by_cases h318 : i.val < 382
  · exact lastColumn_of_range 318 64 columnRange318 i (by omega) h318
  by_cases h382 : i.val < 446
  · exact lastColumn_of_range 382 64 columnRange382 i (by omega) h382
  by_cases h446 : i.val < 510
  · exact lastColumn_of_range 446 64 columnRange446 i (by omega) h446
  by_cases h510 : i.val < 574
  · exact lastColumn_of_range 510 64 columnRange510 i (by omega) h510
  by_cases h574 : i.val < 638
  · exact lastColumn_of_range 574 64 columnRange574 i (by omega) h574
  by_cases h638 : i.val < 702
  · exact lastColumn_of_range 638 64 columnRange638 i (by omega) h638
  by_cases h702 : i.val < 766
  · exact lastColumn_of_range 702 64 columnRange702 i (by omega) h702
  by_cases h766 : i.val < 830
  · exact lastColumn_of_range 766 64 columnRange766 i (by omega) h766
  by_cases h830 : i.val < 894
  · exact lastColumn_of_range 830 64 columnRange830 i (by omega) h830
  by_cases h894 : i.val < 958
  · exact lastColumn_of_range 894 64 columnRange894 i (by omega) h894
  by_cases h958 : i.val < 1022
  · exact lastColumn_of_range 958 64 columnRange958 i (by omega) h958
  by_cases h1022 : i.val < 1086
  · exact lastColumn_of_range 1022 64 columnRange1022 i (by omega) h1022
  exact lastColumn_of_range 1086 17 columnRange1086 i (by omega) i.isLt

theorem actual_pivot_checks (i : Fin 1103) : checkPivot i = true :=
  all_actual_pivot_checks_of_lastColumn actual_last_pivot_column_zero i

/-- The sole remaining determinant premise for the physical left bank. -/
theorem actual_left_bank_det_of_residual (h : exactScaled.det ≠ 0) :
    (bank01Mod 0).det ≠ 0 :=
  leading_of_tail actual_pivot_checks (tail_det_of_scaled h)

#print axioms actual_last_pivot_column_zero
#print axioms actual_left_bank_det_of_residual
end
end RectangularH3.External.G29.Small01.Bank0
