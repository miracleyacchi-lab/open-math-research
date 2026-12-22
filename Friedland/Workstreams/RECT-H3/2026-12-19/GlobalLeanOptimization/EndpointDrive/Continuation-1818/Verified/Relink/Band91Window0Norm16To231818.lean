import Band91Window0NormData1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem window0_norm16To23_1818 : ∀ i : Fin 8,
    (∑ k : Fin 24, uWindow01818 ⟨16+i.val,by have := i.isLt; omega⟩ k * win0CWords1818[k.val]!) =
      pack betaWindow01818 (List.ofFn (rWindow01818 ⟨16+i.val,by have := i.isLt; omega⟩)) +
      1009 * pack betaWindow01818 (List.ofFn (qWindow01818 ⟨16+i.val,by have := i.isLt; omega⟩)) := by
  decide +kernel

#print axioms window0_norm16To23_1818
end RectangularH3.LowDeficit.BAND
