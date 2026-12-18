import PairedInputA17B71C128R1
import PairedInputA17B71C128Bands

namespace RectangularH3.SmallWide.Paired186.InputA17B71C128.R1
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 44) : (rawLabels s).length=29 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (1 : Fin 17) 722)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 44) (j : Fin 29) : Option (Fin 722) :=
  rawBands.tag (1 : Fin 17) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 71 mass)
    (x : RawVar 722 71 → ℂ) (z : ListOf 722 128) (hx : ChartsAt roster next F x)
    (s : Fin 44) (j : Fin 29) {m : Fin 722} (hm : rawTag s j=some m) :
    box (axis (1 : Fin 17)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (1 : Fin 17) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA17B71C128.R1
