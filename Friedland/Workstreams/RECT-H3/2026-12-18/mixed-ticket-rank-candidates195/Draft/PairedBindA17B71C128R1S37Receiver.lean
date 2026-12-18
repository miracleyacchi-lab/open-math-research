import PairedConcreteA17B71C128R1S37
import OverlapChart1c605007b091275d9afff309

namespace RectangularH3.SmallWide.Paired186.InputA17B71C128.R1.Overlap37.Receiver
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.RepChart153
open RectangularH3.SmallWide.Split188

noncomputable section
abbrev raw := point.map (Int.castRingHom (ZMod 65521))
abbrev source := raw.submatrix (lab roster 1) id
abbrev frame := (frameR1 1).symm

set_option maxRecDepth 2048 in
set_option maxHeartbeats 5000000 in
private theorem pivotExact : pivotLeft source frame = matrixOf OverlapChart1c605007b091275d9afff309.pivot := by
  have h : ∀ i j, pivotLeft source frame i j = matrixOf OverlapChart1c605007b091275d9afff309.pivot i j := by
    decide +kernel
  exact Matrix.ext h

set_option maxRecDepth 2048 in
set_option maxHeartbeats 5000000 in
private theorem restExact : pivotRight source frame = matrixOf OverlapChart1c605007b091275d9afff309.rest := by
  have h : ∀ i j, pivotRight source frame i j = matrixOf OverlapChart1c605007b091275d9afff309.rest i j := by
    decide +kernel
  exact Matrix.ext h

noncomputable def chart : CheckedNormalizedChart194 source frame :=
  OverlapChart1c605007b091275d9afff309.bound source frame pivotExact restExact

#print axioms chart
end
end RectangularH3.SmallWide.Paired186.InputA17B71C128.R1.Overlap37.Receiver
