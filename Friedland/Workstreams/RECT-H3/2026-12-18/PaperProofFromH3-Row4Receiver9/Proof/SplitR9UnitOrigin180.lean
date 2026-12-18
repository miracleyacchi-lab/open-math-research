import SplitR9UnitMiddle180
import SplitR9Recognize180
import SplitUnitPhysicalAny168

namespace RectangularH3.SmallWide.Split180
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.EarlyTransport46 RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171
noncomputable section

theorem r9_zipped_checks (s : Fin 26) : (r9UnitThirdReceipt s).length=26 ∧
    ((r9MiddleReceipt s).zip (r9UnitThirdReceipt s)).all (fun p => decide (r9UnitRule p.1 p.2))=true := by
  fin_cases s <;> decide +kernel

theorem r9_recognized (s : Fin 26) (j : Fin 26) {e : Fin 593}
    (he : e.val=(r9UnitThirdReceipt s)[j.val]!) :
    RecognizedUnit 9 (r9Block.labels s j).val e.val := by
  have hj : j.val<((r9MiddleReceipt s).zip (r9UnitThirdReceipt s)).length := by
    rw [List.length_zip,(r9MiddleCheck s).length_eq,(r9_zipped_checks s).1,min_self]
    exact j.isLt
  have h := List.all_eq_true.mp (r9_zipped_checks s).2 _ (List.getElem_mem hj)
  rw [List.getElem_zip] at h
  apply recognize9
  rw [he,getElem!_pos (r9UnitThirdReceipt s) j.val (by rw [(r9_zipped_checks s).1]; exact j.isLt)]
  exact of_decide_eq_true h

theorem r9_unit_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (s : Fin 26) (j : Fin 26) {e : Fin 593} (he : e.val=(r9UnitThirdReceipt s)[j.val]!) :
    box (axis (9 : Fin 15)) (midRaw x (r9Block.labels s j)) (z e) ∈
      sameRaw roster next address (midRaw x) z :=
  recognized_origin 9 F x z hF hP _ _ (r9_recognized s j he)

#print axioms r9_unit_origin
end
end RectangularH3.SmallWide.Split180
