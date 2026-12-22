import ThirdAllocA20B0Residual0
import ThirdAllocA20B0Residual1
import ThirdAllocA20B0Residual2
import ThirdAllocA20B0Residual3

namespace RectangularH3.EarlyTransport46
def allocationsA20B0 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := allocationsA20B0Residual0 ++ allocationsA20B0Residual1 ++ allocationsA20B0Residual2 ++ allocationsA20B0Residual3

theorem allocationsA20B0_checked : allocationsA20B0.all (fun x => decide (allocReceiptNext 20 x.1 x.2.1 x.2.2)) = true := by
  simp only [allocationsA20B0, List.all_append, allocationsA20B0Residual0_checked, allocationsA20B0Residual1_checked, allocationsA20B0Residual2_checked, allocationsA20B0Residual3_checked, Bool.true_and]

theorem allocationsA20B0_receipt {b r : ℕ} {arr : List (ℕ × ℕ × ℕ)}
    (h : (b,r,arr) ∈ allocationsA20B0) : allocReceiptNext 20 b r arr :=
  of_decide_eq_true (List.all_eq_true.mp allocationsA20B0_checked _ h)

#print axioms allocationsA20B0_receipt
end RectangularH3.EarlyTransport46
