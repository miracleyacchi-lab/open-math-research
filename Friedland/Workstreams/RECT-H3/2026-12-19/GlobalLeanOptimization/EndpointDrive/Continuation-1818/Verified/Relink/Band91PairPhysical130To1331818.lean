import Band91PairPhysicalWords1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed

def pairReadLabel130_1818 (t : Fin 4) : Fin 134 :=
  ⟨130+t.val,by have := t.isLt; omega⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem xExact130_1818 : ∀ (t : Fin 4) (i : Fin 13),
    armCoordXN1818 (pairReadLabel130_1818 t) i = xPairLit1818 (pairReadLabel130_1818 t) i := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem yExact130_1818 : ∀ (t : Fin 4) (i : Fin 13),
    armCoordYN1818 (pairReadLabel130_1818 t) i = yPairLit1818 (pairReadLabel130_1818 t) i := by
  decide +kernel

theorem pairWords130To133_1818 (t : Fin 4) :
    pack betaPair1818 (List.ofFn (pairRawNat1818 (pairReadLabel130_1818 t))) =
      pairWord1818 (pairReadLabel130_1818 t) :=
  pairWord_of_xy1818 (pairReadLabel130_1818 t) (xExact130_1818 t) (yExact130_1818 t)

#print axioms pairWords130To133_1818
end RectangularH3.LowDeficit.BAND
