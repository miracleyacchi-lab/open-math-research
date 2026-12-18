import SplitR13UnitOrigin184
import SplitReceiver13Third184

namespace RectangularH3.SmallWide.Split184
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split168
noncomputable section

theorem r13_unit_third_list (s : Fin 29) :
    r13ThirdReceipt (r13UnitSlots s)=r13UnitThirdReceipt s := by
  fin_cases s <;> decide +kernel

theorem r13_unit_third_readback (s : Fin 29) (j : Fin 26) :
    (r13Third (r13UnitSlots s) j).val=(r13UnitThirdReceipt s)[j.val]! := by
  rw [r13_third_mark_receipt,r13_unit_third_list]

theorem r13_unit_origin_on_full_table (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (s : Fin 29) (j : Fin 26) :
    box (axis (13 : Fin 15)) (midRaw x (r13Block.labels s j)) (z (r13Third (r13UnitSlots s) j)) ∈
      sameRaw roster next address (midRaw x) z :=
  r13_unit_origin F x z hF hP s j (r13_unit_third_readback s j)

#print axioms r13_unit_origin_on_full_table
end
end RectangularH3.SmallWide.Split184
