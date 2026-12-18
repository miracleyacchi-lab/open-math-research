import SplitR4UnitMiddle175
import SplitR4Recognize175
import SplitUnitPhysicalAny168

namespace RectangularH3.SmallWide.Split175
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.EarlyTransport46 RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171
noncomputable section

theorem r4_zipped_checks (s : Fin 27) : (r4UnitThirdReceipt s).length=27 ∧
    ((r4MiddleReceipt s).zip (r4UnitThirdReceipt s)).all (fun p => decide (r4UnitRule p.1 p.2))=true := by
  fin_cases s <;> decide +kernel

theorem r4_recognized (s j : Fin 27) {e : Fin 593}
    (he : e.val=(r4UnitThirdReceipt s)[j.val]!) :
    RecognizedUnit 4 (r4Block.labels s j).val e.val := by
  have hj : j.val<((r4MiddleReceipt s).zip (r4UnitThirdReceipt s)).length := by
    rw [List.length_zip,(r4MiddleCheck s).length_eq,(r4_zipped_checks s).1,min_self]
    exact j.isLt
  have h := List.all_eq_true.mp (r4_zipped_checks s).2 _ (List.getElem_mem hj)
  rw [List.getElem_zip] at h
  apply recognize4
  rw [he,getElem!_pos (r4UnitThirdReceipt s) j.val (by rw [(r4_zipped_checks s).1]; exact j.isLt)]
  exact of_decide_eq_true h

theorem r4_unit_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (s j : Fin 27) {e : Fin 593} (he : e.val=(r4UnitThirdReceipt s)[j.val]!) :
    box (axis (4 : Fin 15)) (midRaw x (r4Block.labels s j)) (z e) ∈
      sameRaw roster next address (midRaw x) z :=
  recognized_origin 4 F x z hF hP _ _ (r4_recognized s j he)

#print axioms r4_unit_origin
end
end RectangularH3.SmallWide.Split175
