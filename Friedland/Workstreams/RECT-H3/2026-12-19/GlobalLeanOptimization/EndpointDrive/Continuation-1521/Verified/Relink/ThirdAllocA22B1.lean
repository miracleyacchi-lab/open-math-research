import ThirdAllocA22B1Residual0
import ThirdAllocA22B1Residual1
import ThirdAllocA22B1Residual2
import ThirdAllocA22B1Residual3
import ThirdAllocA22B1Residual4
import ThirdAllocA22B1Residual5
import ThirdAllocA22B1Residual6
import ThirdAllocA22B1Residual7

namespace RectangularH3.EarlyTransport46
def allocationsA22B1 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := allocationsA22B1Residual0 ++ allocationsA22B1Residual1 ++ allocationsA22B1Residual2 ++ allocationsA22B1Residual3 ++ allocationsA22B1Residual4 ++ allocationsA22B1Residual5 ++ allocationsA22B1Residual6 ++ allocationsA22B1Residual7

theorem allocationsA22B1_checked : allocationsA22B1.all (fun x => decide (allocReceiptNext 22 x.1 x.2.1 x.2.2)) = true := by
  simp only [allocationsA22B1, List.all_append, allocationsA22B1Residual0_checked, allocationsA22B1Residual1_checked, allocationsA22B1Residual2_checked, allocationsA22B1Residual3_checked, allocationsA22B1Residual4_checked, allocationsA22B1Residual5_checked, allocationsA22B1Residual6_checked, allocationsA22B1Residual7_checked, Bool.true_and]

theorem allocationsA22B1_receipt {b r : ℕ} {arr : List (ℕ × ℕ × ℕ)}
    (h : (b,r,arr) ∈ allocationsA22B1) : allocReceiptNext 22 b r arr :=
  of_decide_eq_true (List.all_eq_true.mp allocationsA22B1_checked _ h)

#print axioms allocationsA22B1_receipt
end RectangularH3.EarlyTransport46
