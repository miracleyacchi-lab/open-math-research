import ThirdAllocA22B2Residual0
import ThirdAllocA22B2Residual1
import ThirdAllocA22B2Residual2
import ThirdAllocA22B2Residual3
import ThirdAllocA22B2Residual4
import ThirdAllocA22B2Residual5
import ThirdAllocA22B2Residual6

namespace RectangularH3.EarlyTransport46
def allocationsA22B2 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := allocationsA22B2Residual0 ++ allocationsA22B2Residual1 ++ allocationsA22B2Residual2 ++ allocationsA22B2Residual3 ++ allocationsA22B2Residual4 ++ allocationsA22B2Residual5 ++ allocationsA22B2Residual6

theorem allocationsA22B2_checked : allocationsA22B2.all (fun x => decide (allocReceiptNext 22 x.1 x.2.1 x.2.2)) = true := by
  simp only [allocationsA22B2, List.all_append, allocationsA22B2Residual0_checked, allocationsA22B2Residual1_checked, allocationsA22B2Residual2_checked, allocationsA22B2Residual3_checked, allocationsA22B2Residual4_checked, allocationsA22B2Residual5_checked, allocationsA22B2Residual6_checked, Bool.true_and]

theorem allocationsA22B2_receipt {b r : ℕ} {arr : List (ℕ × ℕ × ℕ)}
    (h : (b,r,arr) ∈ allocationsA22B2) : allocReceiptNext 22 b r arr :=
  of_decide_eq_true (List.all_eq_true.mp allocationsA22B2_checked _ h)

#print axioms allocationsA22B2_receipt
end RectangularH3.EarlyTransport46
