import G29Mixed89SupportCore
namespace RectangularH3.External.G29.Mixed89
set_option maxRecDepth 24000
set_option maxHeartbeats 11000000

theorem receipt4 : ∀ i : Fin 174, checkIndex ⟨696+i.val,by have := i.isLt; omega⟩=true := by
  decide +kernel

#print axioms receipt4
end RectangularH3.External.G29.Mixed89
