import BandWindow0PhysicalRow0
import BandWindow0PhysicalRow1
import BandWindow0PhysicalRow2
import BandWindow0PhysicalRow3
import BandWindow0PhysicalRow4
import BandWindow0PhysicalRow5
import BandWindow0PhysicalRow6
import BandWindow0PhysicalRow7
import BandWindow0PhysicalRow8ActualCol0
import BandWindow0SparseCW10Full1000
import BandWindow0SparseCW11Full0941
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators
set_option maxRecDepth 4000
set_option maxHeartbeats 1400000

theorem win0_A_entry_of_literal_receipts1015 (i : Fin 24) (j : Fin 30)
    (hC : ∀ k : Fin 34, win0CRead i k = win0CArchived i k)
    (hA : (win0CArchived * win0WSmall) i j = win0A i j) :
    win0Physical win0K i j = win0A i j := by
  rw [win0_physical_factor, Matrix.mul_apply, ←hA, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [hC]

private theorem win0_actual_first_eight1015 (i : Fin 8) (j : Fin 30) :
    win0Physical win0K (Fin.castLE (by decide : 8 ≤ 24) i) j =
      win0A (Fin.castLE (by decide : 8 ≤ 24) i) j := by
  fin_cases i
  · exact win0_A_entry_of_literal_receipts1015 0 j win0_C_read_row0 (win0_CW_row0 j)
  · exact win0_A_entry_of_literal_receipts1015 1 j win0_C_read_row1 (win0_CW_row1 j)
  · exact win0_A_entry_of_literal_receipts1015 2 j win0_C_read_row2 (win0_CW_row2 j)
  · exact win0_A_entry_of_literal_receipts1015 3 j win0_C_read_row3 (win0_CW_row3 j)
  · exact win0_A_entry_of_literal_receipts1015 4 j win0_C_read_row4 (win0_CW_row4 j)
  · exact win0_A_entry_of_literal_receipts1015 5 j win0_C_read_row5 (win0_CW_row5 j)
  · exact win0_A_entry_of_literal_receipts1015 6 j win0_C_read_row6 (win0_CW_row6 j)
  · exact win0_A_entry_of_literal_receipts1015 7 j win0_C_read_row7 (win0_CW_row7 j)

/-- The 419 physical coefficients not supplied by the 10:15 baseline receipts. -/
def Win0Unmatched1015 (i : Fin 24) (j : Fin 30) : Prop :=
  (i = 8 ∧ j ≠ 0) ∨ i = 9 ∨ 12 ≤ i.val

theorem win0_A_exact_on_prior_scope1015 (i : Fin 24) (j : Fin 30)
    (h : ¬ Win0Unmatched1015 i j) :
    win0Physical win0K i j = win0A i j := by
  by_cases h0 : i.val < 8
  · exact win0_actual_first_eight1015 ⟨i.val,h0⟩ j
  by_cases h8 : i = 8
  · have hcol : j=0 := by
      by_contra hh
      exact h (Or.inl ⟨h8,hh⟩)
    rw [h8,hcol]
    exact win0_physical_row8_col0
  by_cases h9 : i=9
  · exact False.elim (h (Or.inr (Or.inl h9)))
  by_cases h10 : i=10
  · rw [h10]
    exact win0_actual_CW10_all_1000 j
  by_cases h11 : i=11
  · rw [h11]
    exact win0_actual_CW11_all_0941 j
  · have r8 : i.val≠8 := fun e => h8 (Fin.ext e)
    have r9 : i.val≠9 := fun e => h9 (Fin.ext e)
    have r10 : i.val≠10 := fun e => h10 (Fin.ext e)
    have r11 : i.val≠11 := fun e => h11 (Fin.ext e)
    exact False.elim (h (Or.inr (Or.inr (by omega))))

theorem win0_hA_iff_remaining1015 :
    win0Physical win0K = win0A ↔
      ∀ i j, Win0Unmatched1015 i j → win0Physical win0K i j = win0A i j := by
  constructor
  · intro h i j _
    rw [h]
  · intro h
    apply Matrix.ext
    intro i j
    by_cases hs : Win0Unmatched1015 i j
    · exact h i j hs
    · exact win0_A_exact_on_prior_scope1015 i j hs

#print axioms win0_hA_iff_remaining1015
end RectangularH3.LowDeficit.BAND
