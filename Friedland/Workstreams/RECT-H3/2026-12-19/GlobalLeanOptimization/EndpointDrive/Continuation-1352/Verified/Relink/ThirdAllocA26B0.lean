import ThirdAllocA26B0Residual0
import ThirdAllocA26B0Residual1
import ThirdAllocA26B0Residual2
import ThirdAllocA26B0Residual3
import ThirdAllocA26B0Residual4
import ThirdAllocA26B0Residual5
import ThirdAllocA26B0Residual6

namespace RectangularH3.EarlyTransport46
def allocationsA26B0 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := allocationsA26B0Residual0 ++ allocationsA26B0Residual1 ++ allocationsA26B0Residual2 ++ allocationsA26B0Residual3 ++ allocationsA26B0Residual4 ++ allocationsA26B0Residual5 ++ allocationsA26B0Residual6

theorem allocationsA26B0_checked : allocationsA26B0.all (fun x => decide (allocReceiptNext 26 x.1 x.2.1 x.2.2)) = true := by
  simp only [allocationsA26B0, List.all_append, allocationsA26B0Residual0_checked, allocationsA26B0Residual1_checked, allocationsA26B0Residual2_checked, allocationsA26B0Residual3_checked, allocationsA26B0Residual4_checked, allocationsA26B0Residual5_checked, allocationsA26B0Residual6_checked, Bool.true_and]

theorem allocationsA26B0_receipt {b r : ℕ} {arr : List (ℕ × ℕ × ℕ)}
    (h : (b,r,arr) ∈ allocationsA26B0) : allocReceiptNext 26 b r arr :=
  of_decide_eq_true (List.all_eq_true.mp allocationsA26B0_checked _ h)

#print axioms allocationsA26B0_receipt
end RectangularH3.EarlyTransport46
