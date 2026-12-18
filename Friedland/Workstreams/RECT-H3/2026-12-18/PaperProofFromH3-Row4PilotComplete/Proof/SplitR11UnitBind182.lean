import SplitR11UnitOrigin182
import SplitReceiver11Third182

namespace RectangularH3.SmallWide.Split182
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split168
noncomputable section

theorem r11_unit_third_list (s : Fin 28) :
    r11ThirdReceipt (r11UnitSlots s)=r11UnitThirdReceipt s := by
  fin_cases s <;> decide +kernel

theorem r11_unit_third_readback (s : Fin 28) (j : Fin 26) :
    (r11Third (r11UnitSlots s) j).val=(r11UnitThirdReceipt s)[j.val]! := by
  rw [r11_third_mark_receipt,r11_unit_third_list]

theorem r11_unit_origin_on_full_table (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (s : Fin 28) (j : Fin 26) :
    box (axis (11 : Fin 15)) (midRaw x (r11Block.labels s j)) (z (r11Third (r11UnitSlots s) j)) ∈
      sameRaw roster next address (midRaw x) z :=
  r11_unit_origin F x z hF hP s j (r11_unit_third_readback s j)

#print axioms r11_unit_origin_on_full_table
end
end RectangularH3.SmallWide.Split182
