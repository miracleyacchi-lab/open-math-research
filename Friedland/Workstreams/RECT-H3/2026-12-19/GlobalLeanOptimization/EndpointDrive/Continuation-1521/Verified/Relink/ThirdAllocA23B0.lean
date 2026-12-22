import ThirdAllocA23B0Residual0
import ThirdAllocA23B0Residual1
import ThirdAllocA23B0Residual2
import ThirdAllocA23B0Residual3
import ThirdAllocA23B0Residual4
import ThirdAllocA23B0Residual5
import ThirdAllocA23B0Residual6
import ThirdAllocA23B0Residual7

namespace RectangularH3.EarlyTransport46
def allocationsA23B0 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := allocationsA23B0Residual0 ++ allocationsA23B0Residual1 ++ allocationsA23B0Residual2 ++ allocationsA23B0Residual3 ++ allocationsA23B0Residual4 ++ allocationsA23B0Residual5 ++ allocationsA23B0Residual6 ++ allocationsA23B0Residual7

theorem allocationsA23B0_checked : allocationsA23B0.all (fun x => decide (allocReceiptNext 23 x.1 x.2.1 x.2.2)) = true := by
  simp only [allocationsA23B0, List.all_append, allocationsA23B0Residual0_checked, allocationsA23B0Residual1_checked, allocationsA23B0Residual2_checked, allocationsA23B0Residual3_checked, allocationsA23B0Residual4_checked, allocationsA23B0Residual5_checked, allocationsA23B0Residual6_checked, allocationsA23B0Residual7_checked, Bool.true_and]

theorem allocationsA23B0_receipt {b r : ℕ} {arr : List (ℕ × ℕ × ℕ)}
    (h : (b,r,arr) ∈ allocationsA23B0) : allocReceiptNext 23 b r arr :=
  of_decide_eq_true (List.all_eq_true.mp allocationsA23B0_checked _ h)

#print axioms allocationsA23B0_receipt
end RectangularH3.EarlyTransport46
