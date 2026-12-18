import SplitR1UnitProof168
import SplitR1Recognize168
import SplitUnitPhysicalAny168
import SplitReceiver1ActualThird168

namespace RectangularH3.SmallWide.Split168
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
noncomputable section

theorem receiver1_unit_origin (F : Frames) (p : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw p) (lab roster g)) (Hc F p g))
    (hP : ∀ i (j : Pick i), (((labels (midRaw p) (lab roster i))*
      Hc F p (next i)).submatrix j id).det≠0)
    (s : Fin 28) (j : Fin 26) :
    box (axis 1) (midRaw p (label1 s j)) (z (unit1Third s j)) ∈
      sameRaw roster next address (midRaw p) z := by
  apply recognized_origin 1 F p z hF hP
  apply r1_rule_recognized
  rw [r1_compact_mark_receipt,getElem!_pos _ _ (by rw [(r1check s).2.2.1]; exact j.isLt)]
  exact r1_geometry_rule s j

#print axioms receiver1_unit_origin
end
end RectangularH3.SmallWide.Split168
