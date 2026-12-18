import SplitR2BankEmbed172

namespace RectangularH3.SmallWide.Split169

/-- Raw middle readback, distinct from the surviving combination coordinate
whose actual middle is expanded by the donor frame. -/
def r2BankActualMiddle (s : Fin 12) : R2ActualBank s → Option ℕ :=
  let X := r2EmbeddingData s
  Sum.elim
    (Sum.elim (fun i : Fin X.units.length => some (X.base+X.units[i.val]))
              (fun _ : Fin X.survivors.length => none))
    (Sum.elim (fun i : Fin X.outside.length => some X.outside[i.val])
              (fun i : Fin X.reserved.length => some (X.succBase+X.reserved[i.val])))

theorem r2BankBind (s : Fin 12) : ∀ j : R2ActualBank s,
    r2BankActualMiddle s j =
      r2ReceiptMiddleLiteral s (r2BankToReceipt s (r2ActualBankTransport s j)) := by
  fin_cases s <;> decide +kernel

theorem r2BankBind_equiv (s : Fin 12) (j : R2ActualBank s) :
    r2BankActualMiddle s j = r2ReceiptMiddleLiteral s (r2ActualBankEquiv s j) :=
  r2BankBind s j

#print axioms r2BankBind_equiv
end RectangularH3.SmallWide.Split169
