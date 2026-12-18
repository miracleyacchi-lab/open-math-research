import SplitR13UnitMiddle184
import SplitR13Recognize184
import SplitUnitPhysicalAny168

namespace RectangularH3.SmallWide.Split184
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.EarlyTransport46 RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171
noncomputable section

theorem r13_zipped_checks (s : Fin 29) : (r13UnitThirdReceipt s).length=26 ∧
    ((r13MiddleReceipt s).zip (r13UnitThirdReceipt s)).all (fun p => decide (r13UnitRule p.1 p.2))=true := by
  fin_cases s <;> decide +kernel

theorem r13_recognized (s : Fin 29) (j : Fin 26) {e : Fin 593}
    (he : e.val=(r13UnitThirdReceipt s)[j.val]!) :
    RecognizedUnit 13 (r13Block.labels s j).val e.val := by
  have hj : j.val<((r13MiddleReceipt s).zip (r13UnitThirdReceipt s)).length := by
    rw [List.length_zip,(r13MiddleCheck s).length_eq,(r13_zipped_checks s).1,min_self]
    exact j.isLt
  have h := List.all_eq_true.mp (r13_zipped_checks s).2 _ (List.getElem_mem hj)
  rw [List.getElem_zip] at h
  apply recognize13
  rw [he,getElem!_pos (r13UnitThirdReceipt s) j.val (by rw [(r13_zipped_checks s).1]; exact j.isLt)]
  exact of_decide_eq_true h

theorem r13_unit_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (s : Fin 29) (j : Fin 26) {e : Fin 593} (he : e.val=(r13UnitThirdReceipt s)[j.val]!) :
    box (axis (13 : Fin 15)) (midRaw x (r13Block.labels s j)) (z e) ∈
      sameRaw roster next address (midRaw x) z :=
  recognized_origin 13 F x z hF hP _ _ (r13_recognized s j he)

#print axioms r13_unit_origin
end
end RectangularH3.SmallWide.Split184
