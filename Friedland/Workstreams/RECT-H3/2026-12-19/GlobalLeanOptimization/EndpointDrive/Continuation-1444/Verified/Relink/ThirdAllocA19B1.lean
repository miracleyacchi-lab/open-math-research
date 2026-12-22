import ThirdAllocA19B1Residual0
import ThirdAllocA19B1Residual1
import ThirdAllocA19B1Residual2
import ThirdAllocA19B1Residual3

namespace RectangularH3.EarlyTransport46
def allocationsA19B1 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := allocationsA19B1Residual0 ++ allocationsA19B1Residual1 ++ allocationsA19B1Residual2 ++ allocationsA19B1Residual3

theorem allocationsA19B1_checked : allocationsA19B1.all (fun x => decide (allocReceiptNext 19 x.1 x.2.1 x.2.2)) = true := by
  simp only [allocationsA19B1, List.all_append, allocationsA19B1Residual0_checked, allocationsA19B1Residual1_checked, allocationsA19B1Residual2_checked, allocationsA19B1Residual3_checked, Bool.true_and]

theorem allocationsA19B1_receipt {b r : ℕ} {arr : List (ℕ × ℕ × ℕ)}
    (h : (b,r,arr) ∈ allocationsA19B1) : allocReceiptNext 19 b r arr :=
  of_decide_eq_true (List.all_eq_true.mp allocationsA19B1_checked _ h)

#print axioms allocationsA19B1_receipt
end RectangularH3.EarlyTransport46
