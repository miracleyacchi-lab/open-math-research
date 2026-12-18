import SplitOrdinaryReceiptOrder186

namespace RectangularH3.SmallWide.Split186
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split172
noncomputable section
variable {r b m s t d : ℕ} {X : BankSpec}

def bankRawLabel (h : BankOK r b m s t d X) : BankIndex X → Option (Fin r)
  | .inl (.inl j) => some ((frozenLabels h).donor (unitsEmb h j))
  | .inl (.inr _) => none
  | .inr (.inl j) => some ((frozenLabels h).ordinary j)
  | .inr (.inr j) => some ((frozenLabels h).successor ((frozenLabels h).reserved j))

/-- Literal non-combination rows inside a mixed seat can use the
same physical-unit origin checker as rows of a pure seat. -/
theorem bank_raw_label_eval (h : BankOK r b m s t d X)
    (S : Fin s ⊕ Fin (b-s) ≃ Fin b) (E : Fin (b-s) ⊕ Fin d ≃ Fin m)
    (p : RawVar r b → ℂ) (j : BankIndex X) {m0 : Fin r}
    (hm : bankRawLabel h j = some m0) :
    (fun k => eval p (nestedRow (frozenLabels h) S E
      (unitsEmb h) (survivorsEmb h) X.cutoff j k)) = fun k => p (m0,k) := by
  rcases j with (j|j)|(j|j)
  all_goals simp only [bankRawLabel,Option.some.injEq,reduceCtorEq] at hm
  all_goals first | contradiction | (subst m0; funext k; simp [nestedRow,rawPoly])

#print axioms bank_raw_label_eval
end
end RectangularH3.SmallWide.Split186
