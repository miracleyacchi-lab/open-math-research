import FiveM21RoleDefs1302

namespace RectangularH3.FiveM21Plan1302
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem roles_pair11302 (i : Fin 2) (t : C) (f : Bool × Bool) :
    rolesProp ⟨2+i.val,by have:=i.isLt;omega⟩ t f := by
  revert i t f
  decide +kernel
#print axioms roles_pair11302
end RectangularH3.FiveM21Plan1302
