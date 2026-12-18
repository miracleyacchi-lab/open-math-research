import PairedCatalogSplitA24B82C201R1Rows
import PairedInputA24B82C201Bands

namespace RectangularH3.SmallWide.Paired186.InputA24B82C201.R1
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 93) : (rawLabels s).length=28 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (1 : Fin 24) 1297)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 93) (j : Fin 28) : Option (Fin 1297) :=
  rawBands.tag (1 : Fin 24) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 82 mass)
    (x : RawVar 1297 82 → ℂ) (z : ListOf 1297 201) (hx : ChartsAt roster next F x)
    (s : Fin 93) (j : Fin 28) {m : Fin 1297} (hm : rawTag s j=some m) :
    box (axis (1 : Fin 24)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (1 : Fin 24) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA24B82C201.R1
