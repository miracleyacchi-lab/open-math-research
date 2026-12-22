import ThirdAllocA29B0Residual0
import ThirdAllocA29B0Residual1

namespace RectangularH3.EarlyTransport46
def allocationsA29B0 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := allocationsA29B0Residual0 ++ allocationsA29B0Residual1

theorem allocationsA29B0_checked : allocationsA29B0.all (fun x => decide (allocReceiptNext 29 x.1 x.2.1 x.2.2)) = true := by
  simp only [allocationsA29B0, List.all_append, allocationsA29B0Residual0_checked, allocationsA29B0Residual1_checked, Bool.true_and]

theorem allocationsA29B0_receipt {b r : ℕ} {arr : List (ℕ × ℕ × ℕ)}
    (h : (b,r,arr) ∈ allocationsA29B0) : allocReceiptNext 29 b r arr :=
  of_decide_eq_true (List.all_eq_true.mp allocationsA29B0_checked _ h)

#print axioms allocationsA29B0_receipt
end RectangularH3.EarlyTransport46
