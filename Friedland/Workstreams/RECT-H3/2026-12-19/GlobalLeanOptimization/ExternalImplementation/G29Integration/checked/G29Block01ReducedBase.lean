import G29Block01Kernel

namespace RectangularH3.External.G29
open RectangularH3.Packet Matrix
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def literalXMod01 (j : Fin 2208) (i : Fin 25) : F01 :=
  rawX01Int (pointRowX j) i
def literalYMod01 (j : Fin 2208) (i : Fin 47) : F01 :=
  rawY01Int (pointRowY j) i
def literalZMod01 (j : Fin 2208) (k : Fin 2) : F01 :=
  intThird01 (.inr j) (axisOfFin2 k).val

def reducedMod01 : Matrix QIdx01 (Fin 2208) F01 :=
  Matrix.of fun q idx => proj01 (fun p => modLiteral01 p (.inr idx)) q

end
end RectangularH3.External.G29
