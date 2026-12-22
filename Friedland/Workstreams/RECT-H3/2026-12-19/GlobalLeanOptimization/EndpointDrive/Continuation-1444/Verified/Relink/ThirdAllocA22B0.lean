import ThirdAllocA22B0Residual0
import ThirdAllocA22B0Residual1
import ThirdAllocA22B0Residual2
import ThirdAllocA22B0Residual3
import ThirdAllocA22B0Residual4
import ThirdAllocA22B0Residual5
import ThirdAllocA22B0Residual6
import ThirdAllocA22B0Residual7

namespace RectangularH3.EarlyTransport46
def allocationsA22B0 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := allocationsA22B0Residual0 ++ allocationsA22B0Residual1 ++ allocationsA22B0Residual2 ++ allocationsA22B0Residual3 ++ allocationsA22B0Residual4 ++ allocationsA22B0Residual5 ++ allocationsA22B0Residual6 ++ allocationsA22B0Residual7

theorem allocationsA22B0_checked : allocationsA22B0.all (fun x => decide (allocReceiptNext 22 x.1 x.2.1 x.2.2)) = true := by
  simp only [allocationsA22B0, List.all_append, allocationsA22B0Residual0_checked, allocationsA22B0Residual1_checked, allocationsA22B0Residual2_checked, allocationsA22B0Residual3_checked, allocationsA22B0Residual4_checked, allocationsA22B0Residual5_checked, allocationsA22B0Residual6_checked, allocationsA22B0Residual7_checked, Bool.true_and]

theorem allocationsA22B0_receipt {b r : ℕ} {arr : List (ℕ × ℕ × ℕ)}
    (h : (b,r,arr) ∈ allocationsA22B0) : allocReceiptNext 22 b r arr :=
  of_decide_eq_true (List.all_eq_true.mp allocationsA22B0_checked _ h)

#print axioms allocationsA22B0_receipt
end RectangularH3.EarlyTransport46
