import FiveM13RoleDefs1302

namespace RectangularH3.FiveM13Plan1225
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem roles_pair01302 (i : Fin 2) (t : C) (f : Bool × Bool) :
    rolesProp ⟨0+i.val,by have:=i.isLt;omega⟩ t f := by
  revert i t f
  decide +kernel
#print axioms roles_pair01302
end RectangularH3.FiveM13Plan1225
