import ThirdAllocA27B0Residual0
import ThirdAllocA27B0Residual1
import ThirdAllocA27B0Residual2
import ThirdAllocA27B0Residual3
import ThirdAllocA27B0Residual4
import ThirdAllocA27B0Residual5

namespace RectangularH3.EarlyTransport46
def allocationsA27B0 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := allocationsA27B0Residual0 ++ allocationsA27B0Residual1 ++ allocationsA27B0Residual2 ++ allocationsA27B0Residual3 ++ allocationsA27B0Residual4 ++ allocationsA27B0Residual5

theorem allocationsA27B0_checked : allocationsA27B0.all (fun x => decide (allocReceiptNext 27 x.1 x.2.1 x.2.2)) = true := by
  simp only [allocationsA27B0, List.all_append, allocationsA27B0Residual0_checked, allocationsA27B0Residual1_checked, allocationsA27B0Residual2_checked, allocationsA27B0Residual3_checked, allocationsA27B0Residual4_checked, allocationsA27B0Residual5_checked, Bool.true_and]

theorem allocationsA27B0_receipt {b r : ℕ} {arr : List (ℕ × ℕ × ℕ)}
    (h : (b,r,arr) ∈ allocationsA27B0) : allocReceiptNext 27 b r arr :=
  of_decide_eq_true (List.all_eq_true.mp allocationsA27B0_checked _ h)

#print axioms allocationsA27B0_receipt
end RectangularH3.EarlyTransport46
