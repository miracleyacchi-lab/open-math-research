import ThirdAllocA20B2Residual0
import ThirdAllocA20B2Residual1
import ThirdAllocA20B2Residual2
import ThirdAllocA20B2Residual3

namespace RectangularH3.EarlyTransport46
def allocationsA20B2 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := allocationsA20B2Residual0 ++ allocationsA20B2Residual1 ++ allocationsA20B2Residual2 ++ allocationsA20B2Residual3

theorem allocationsA20B2_checked : allocationsA20B2.all (fun x => decide (allocReceiptNext 20 x.1 x.2.1 x.2.2)) = true := by
  simp only [allocationsA20B2, List.all_append, allocationsA20B2Residual0_checked, allocationsA20B2Residual1_checked, allocationsA20B2Residual2_checked, allocationsA20B2Residual3_checked, Bool.true_and]

theorem allocationsA20B2_receipt {b r : ℕ} {arr : List (ℕ × ℕ × ℕ)}
    (h : (b,r,arr) ∈ allocationsA20B2) : allocReceiptNext 20 b r arr :=
  of_decide_eq_true (List.all_eq_true.mp allocationsA20B2_checked _ h)

#print axioms allocationsA20B2_receipt
end RectangularH3.EarlyTransport46
