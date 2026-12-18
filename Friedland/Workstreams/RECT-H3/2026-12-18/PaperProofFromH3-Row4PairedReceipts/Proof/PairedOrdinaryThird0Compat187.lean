import PairedOrdinaryThird0187

namespace RectangularH3.SmallWide.Paired187.Ordinary

theorem labels0_eq_w186 (i : Fin 44) :
    labels0 i = Paired186.Ordinary.labels0 i := by
  fin_cases i <;> rfl

/-- Generated receiver0 marks agree exactly with the accepted W186
physical and middle interfaces, in the same order. -/
theorem mark0_eq_w186 (i : Fin 44) (j : Fin 28) :
    mark0 i j=Paired186.Ordinary.mark0 i j := by
  apply Fin.ext
  rw [mark0_readback,labels0_eq_w186]
  let h : j.val<(Paired186.Ordinary.labels0 i).length :=
    Nat.lt_of_lt_of_eq j.isLt (Paired186.Ordinary.checks0 i).1.symm
  exact getElem!_pos (Paired186.Ordinary.labels0 i) j.val h

#print axioms mark0_eq_w186
end RectangularH3.SmallWide.Paired187.Ordinary
