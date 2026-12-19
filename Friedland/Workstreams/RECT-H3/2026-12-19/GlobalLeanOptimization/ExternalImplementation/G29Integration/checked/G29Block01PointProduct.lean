import G29Block01ReducedBase

namespace RectangularH3.External.G29
open RectangularH3.Packet Matrix
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

theorem selected_slice_outer01 (k : Fin 2) (j : Fin 2208) :
    slice01 k (fun t => modLiteral01 t (.inr j)) =
        fun i v => literalXMod01 j i * (literalYMod01 j v * literalZMod01 j k) := by
    funext i v
    change ((rawX01Int (pointRowX j) i * (rawY01Int (pointRowY j) v *
      intThird01 (.inr j) (axisOfFin2 k).val) : Int) : F01) = _
    exact (Int.cast_mul _ _).trans (congrArg (fun z : F01 =>
      (rawX01Int (pointRowX j) i : F01) * z) (Int.cast_mul _ _))

#print axioms selected_slice_outer01
end
end RectangularH3.External.G29
