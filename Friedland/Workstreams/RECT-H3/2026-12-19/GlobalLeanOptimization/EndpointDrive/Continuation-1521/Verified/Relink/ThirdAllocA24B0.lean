import ThirdAllocA24B0Residual0
import ThirdAllocA24B0Residual1
import ThirdAllocA24B0Residual2
import ThirdAllocA24B0Residual3
import ThirdAllocA24B0Residual4
import ThirdAllocA24B0Residual5
import ThirdAllocA24B0Residual6
import ThirdAllocA24B0Residual7

namespace RectangularH3.EarlyTransport46
def allocationsA24B0 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := allocationsA24B0Residual0 ++ allocationsA24B0Residual1 ++ allocationsA24B0Residual2 ++ allocationsA24B0Residual3 ++ allocationsA24B0Residual4 ++ allocationsA24B0Residual5 ++ allocationsA24B0Residual6 ++ allocationsA24B0Residual7

theorem allocationsA24B0_checked : allocationsA24B0.all (fun x => decide (allocReceiptNext 24 x.1 x.2.1 x.2.2)) = true := by
  simp only [allocationsA24B0, List.all_append, allocationsA24B0Residual0_checked, allocationsA24B0Residual1_checked, allocationsA24B0Residual2_checked, allocationsA24B0Residual3_checked, allocationsA24B0Residual4_checked, allocationsA24B0Residual5_checked, allocationsA24B0Residual6_checked, allocationsA24B0Residual7_checked, Bool.true_and]

theorem allocationsA24B0_receipt {b r : ℕ} {arr : List (ℕ × ℕ × ℕ)}
    (h : (b,r,arr) ∈ allocationsA24B0) : allocReceiptNext 24 b r arr :=
  of_decide_eq_true (List.all_eq_true.mp allocationsA24B0_checked _ h)

#print axioms allocationsA24B0_receipt
end RectangularH3.EarlyTransport46
