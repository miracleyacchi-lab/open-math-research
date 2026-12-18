import SplitR3UnitMiddle174
import SplitR3Recognize174
import SplitUnitPhysicalAny168

namespace RectangularH3.SmallWide.Split174
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.EarlyTransport46 RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171
noncomputable section

theorem r3_zipped_checks (s : Fin 26) : (r3UnitThirdReceipt s).length=26 ∧
    ((r3MiddleReceipt s).zip (r3UnitThirdReceipt s)).all (fun p => decide (r3UnitRule p.1 p.2))=true := by
  fin_cases s <;> decide +kernel

theorem r3_recognized (s j : Fin 26) {e : Fin 593}
    (he : e.val=(r3UnitThirdReceipt s)[j.val]!) :
    RecognizedUnit 3 (r3Block.labels s j).val e.val := by
  have hj : j.val<((r3MiddleReceipt s).zip (r3UnitThirdReceipt s)).length := by
    rw [List.length_zip,(r3MiddleCheck s).length_eq,(r3_zipped_checks s).1,min_self]
    exact j.isLt
  have h := List.all_eq_true.mp (r3_zipped_checks s).2 _ (List.getElem_mem hj)
  rw [List.getElem_zip] at h
  apply recognize3
  rw [he,getElem!_pos (r3UnitThirdReceipt s) j.val (by rw [(r3_zipped_checks s).1]; exact j.isLt)]
  exact of_decide_eq_true h

theorem r3_unit_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (s j : Fin 26) {e : Fin 593} (he : e.val=(r3UnitThirdReceipt s)[j.val]!) :
    box (axis (3 : Fin 15)) (midRaw x (r3Block.labels s j)) (z e) ∈
      sameRaw roster next address (midRaw x) z :=
  recognized_origin 3 F x z hF hP _ _ (r3_recognized s j he)

#print axioms r3_unit_origin
end
end RectangularH3.SmallWide.Split174
