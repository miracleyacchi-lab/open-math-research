import ThirdAllocA19B0Residual0
import ThirdAllocA19B0Residual1
import ThirdAllocA19B0Residual2
import ThirdAllocA19B0Residual3

namespace RectangularH3.EarlyTransport46
def allocationsA19B0 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := allocationsA19B0Residual0 ++ allocationsA19B0Residual1 ++ allocationsA19B0Residual2 ++ allocationsA19B0Residual3

theorem allocationsA19B0_checked : allocationsA19B0.all (fun x => decide (allocReceiptNext 19 x.1 x.2.1 x.2.2)) = true := by
  simp only [allocationsA19B0, List.all_append, allocationsA19B0Residual0_checked, allocationsA19B0Residual1_checked, allocationsA19B0Residual2_checked, allocationsA19B0Residual3_checked, Bool.true_and]

theorem allocationsA19B0_receipt {b r : ℕ} {arr : List (ℕ × ℕ × ℕ)}
    (h : (b,r,arr) ∈ allocationsA19B0) : allocReceiptNext 19 b r arr :=
  of_decide_eq_true (List.all_eq_true.mp allocationsA19B0_checked _ h)

#print axioms allocationsA19B0_receipt
end RectangularH3.EarlyTransport46
