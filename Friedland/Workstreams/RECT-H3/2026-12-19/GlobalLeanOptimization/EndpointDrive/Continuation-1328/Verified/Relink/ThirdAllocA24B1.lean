import ThirdAllocA24B1Residual0
import ThirdAllocA24B1Residual1
import ThirdAllocA24B1Residual2

namespace RectangularH3.EarlyTransport46
def allocationsA24B1 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := allocationsA24B1Residual0 ++ allocationsA24B1Residual1 ++ allocationsA24B1Residual2

theorem allocationsA24B1_checked : allocationsA24B1.all (fun x => decide (allocReceiptNext 24 x.1 x.2.1 x.2.2)) = true := by
  simp only [allocationsA24B1, List.all_append, allocationsA24B1Residual0_checked, allocationsA24B1Residual1_checked, allocationsA24B1Residual2_checked, Bool.true_and]

theorem allocationsA24B1_receipt {b r : ℕ} {arr : List (ℕ × ℕ × ℕ)}
    (h : (b,r,arr) ∈ allocationsA24B1) : allocReceiptNext 24 b r arr :=
  of_decide_eq_true (List.all_eq_true.mp allocationsA24B1_checked _ h)

#print axioms allocationsA24B1_receipt
end RectangularH3.EarlyTransport46
