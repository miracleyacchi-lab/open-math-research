import PairedInputA17B76C147R11
import PairedInputA17B76C147Bands

namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R11
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 53) : (rawLabels s).length=29 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (11 : Fin 17) 798)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 53) (j : Fin 29) : Option (Fin 798) :=
  rawBands.tag (11 : Fin 17) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 76 mass)
    (x : RawVar 798 76 → ℂ) (z : ListOf 798 147) (hx : ChartsAt roster next F x)
    (s : Fin 53) (j : Fin 29) {m : Fin 798} (hm : rawTag s j=some m) :
    box (axis (11 : Fin 17)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (11 : Fin 17) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R11
