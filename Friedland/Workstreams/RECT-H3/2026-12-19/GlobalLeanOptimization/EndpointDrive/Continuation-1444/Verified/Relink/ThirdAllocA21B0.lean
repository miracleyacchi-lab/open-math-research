import ThirdAllocA21B0Residual0
import ThirdAllocA21B0Residual1
import ThirdAllocA21B0Residual2
import ThirdAllocA21B0Residual3
import ThirdAllocA21B0Residual4
import ThirdAllocA21B0Residual5
import ThirdAllocA21B0Residual6
import ThirdAllocA21B0Residual7

namespace RectangularH3.EarlyTransport46
def allocationsA21B0 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := allocationsA21B0Residual0 ++ allocationsA21B0Residual1 ++ allocationsA21B0Residual2 ++ allocationsA21B0Residual3 ++ allocationsA21B0Residual4 ++ allocationsA21B0Residual5 ++ allocationsA21B0Residual6 ++ allocationsA21B0Residual7

theorem allocationsA21B0_checked : allocationsA21B0.all (fun x => decide (allocReceiptNext 21 x.1 x.2.1 x.2.2)) = true := by
  simp only [allocationsA21B0, List.all_append, allocationsA21B0Residual0_checked, allocationsA21B0Residual1_checked, allocationsA21B0Residual2_checked, allocationsA21B0Residual3_checked, allocationsA21B0Residual4_checked, allocationsA21B0Residual5_checked, allocationsA21B0Residual6_checked, allocationsA21B0Residual7_checked, Bool.true_and]

theorem allocationsA21B0_receipt {b r : ℕ} {arr : List (ℕ × ℕ × ℕ)}
    (h : (b,r,arr) ∈ allocationsA21B0) : allocReceiptNext 21 b r arr :=
  of_decide_eq_true (List.all_eq_true.mp allocationsA21B0_checked _ h)

#print axioms allocationsA21B0_receipt
end RectangularH3.EarlyTransport46
