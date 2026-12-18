import SplitR4UnitOrigin175
import SplitReceiver4Third175

namespace RectangularH3.SmallWide.Split175
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split168
noncomputable section

theorem r4_unit_third_list (s : Fin 27) :
    r4ThirdReceipt (r4UnitSlots s)=r4UnitThirdReceipt s := by
  fin_cases s <;> decide +kernel

theorem r4_unit_third_readback (s j : Fin 27) :
    (r4Third (r4UnitSlots s) j).val=(r4UnitThirdReceipt s)[j.val]! := by
  rw [r4_third_mark_receipt,r4_unit_third_list]

theorem r4_unit_origin_on_full_table (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (s j : Fin 27) :
    box (axis (4 : Fin 15)) (midRaw x (r4Block.labels s j)) (z (r4Third (r4UnitSlots s) j)) ∈
      sameRaw roster next address (midRaw x) z :=
  r4_unit_origin F x z hF hP s j (r4_unit_third_readback s j)

#print axioms r4_unit_origin_on_full_table
end
end RectangularH3.SmallWide.Split175
