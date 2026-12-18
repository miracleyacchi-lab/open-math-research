import SplitR2NestedPhysical172
import SplitR2BankBind172

namespace RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split169
noncomputable section

/-- Combination bank records the same masked donor index as the
receipt-ordered physical-origin theorem. -/
def r2BankActualCore (s : Fin 12) : R2ActualBank s → Option (ℕ × ℕ × ℕ) :=
  let X := r2EmbeddingData s
  Sum.elim (Sum.elim (fun _ : Fin X.units.length => none)
    (fun j : Fin X.survivors.length =>
      some (if X.base=0 then 0 else 14,X.survivors.head!,X.survivors[j.val])))
    (fun _ : Fin X.outside.length ⊕ Fin X.reserved.length => none)

theorem r2_bank_physical_receipt (s : Fin 12) :
    ∀ j : R2ActualBank s,
      let r := r2BankToReceipt s (r2ActualBankTransport s j)
      r2BankActualMiddle s j=r2NestedUnitLabel s r ∧ r2BankActualCore s j=r2CoreLabel s r := by
  fin_cases s <;> decide +kernel

theorem r2_bank_physical_equiv (s : Fin 12) (j : R2ActualBank s) :
    r2BankActualMiddle s j=r2NestedUnitLabel s (r2ActualBankEquiv s j) ∧
      r2BankActualCore s j=r2CoreLabel s (r2ActualBankEquiv s j) :=
  r2_bank_physical_receipt s j

#print axioms r2_bank_physical_equiv
end
end RectangularH3.SmallWide.Split171
