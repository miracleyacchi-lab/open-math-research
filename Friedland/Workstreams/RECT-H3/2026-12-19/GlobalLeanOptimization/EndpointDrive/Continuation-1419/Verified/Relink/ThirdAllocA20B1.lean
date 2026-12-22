import ThirdAllocA20B1Residual0
import ThirdAllocA20B1Residual1
import ThirdAllocA20B1Residual2
import ThirdAllocA20B1Residual3

namespace RectangularH3.EarlyTransport46
def allocationsA20B1 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := allocationsA20B1Residual0 ++ allocationsA20B1Residual1 ++ allocationsA20B1Residual2 ++ allocationsA20B1Residual3

theorem allocationsA20B1_checked : allocationsA20B1.all (fun x => decide (allocReceiptNext 20 x.1 x.2.1 x.2.2)) = true := by
  simp only [allocationsA20B1, List.all_append, allocationsA20B1Residual0_checked, allocationsA20B1Residual1_checked, allocationsA20B1Residual2_checked, allocationsA20B1Residual3_checked, Bool.true_and]

theorem allocationsA20B1_receipt {b r : ℕ} {arr : List (ℕ × ℕ × ℕ)}
    (h : (b,r,arr) ∈ allocationsA20B1) : allocReceiptNext 20 b r arr :=
  of_decide_eq_true (List.all_eq_true.mp allocationsA20B1_checked _ h)

#print axioms allocationsA20B1_receipt
end RectangularH3.EarlyTransport46
