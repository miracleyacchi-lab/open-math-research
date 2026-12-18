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

end
end RectangularH3.SmallWide.Paired186.InputA17B71C128.R1.Overlap37.Receiver
