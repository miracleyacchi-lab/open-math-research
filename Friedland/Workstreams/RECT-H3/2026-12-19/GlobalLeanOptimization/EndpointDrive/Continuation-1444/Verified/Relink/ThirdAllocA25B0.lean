import ThirdAllocA25B0Residual0
import ThirdAllocA25B0Residual1
import ThirdAllocA25B0Residual2
import ThirdAllocA25B0Residual3
import ThirdAllocA25B0Residual4
import ThirdAllocA25B0Residual5
import ThirdAllocA25B0Residual6

namespace RectangularH3.EarlyTransport46
def allocationsA25B0 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := allocationsA25B0Residual0 ++ allocationsA25B0Residual1 ++ allocationsA25B0Residual2 ++ allocationsA25B0Residual3 ++ allocationsA25B0Residual4 ++ allocationsA25B0Residual5 ++ allocationsA25B0Residual6

theorem allocationsA25B0_checked : allocationsA25B0.all (fun x => decide (allocReceiptNext 25 x.1 x.2.1 x.2.2)) = true := by
  simp only [allocationsA25B0, List.all_append, allocationsA25B0Residual0_checked, allocationsA25B0Residual1_checked, allocationsA25B0Residual2_checked, allocationsA25B0Residual3_checked, allocationsA25B0Residual4_checked, allocationsA25B0Residual5_checked, allocationsA25B0Residual6_checked, Bool.true_and]

theorem allocationsA25B0_receipt {b r : ℕ} {arr : List (ℕ × ℕ × ℕ)}
    (h : (b,r,arr) ∈ allocationsA25B0) : allocReceiptNext 25 b r arr :=
  of_decide_eq_true (List.all_eq_true.mp allocationsA25B0_checked _ h)

#print axioms allocationsA25B0_receipt
end RectangularH3.EarlyTransport46
