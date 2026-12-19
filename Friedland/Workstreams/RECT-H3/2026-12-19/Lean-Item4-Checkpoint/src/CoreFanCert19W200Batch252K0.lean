import CoreFanCert19W200Data
import CoreFanCert19W200Raw


namespace RectangularH3.FortyEight.SmallWide.Certificate19W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock0 :
    ∀ i : Fin 10, i.val/2=0 → ∀ j : Fin 10,
      corePackedMul200 10 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock0

end
end RectangularH3.FortyEight.SmallWide.Certificate19W200

namespace RectangularH3.FortyEight.SmallWide.Certificate19W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock0 :
    ∀ i : Fin 10, i.val/2=0 → ∀ j : Fin 10,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 10) (Fin 10) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock0

end
end RectangularH3.FortyEight.SmallWide.Certificate19W200

namespace RectangularH3.FortyEight.SmallWide.Certificate19W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock1 :
    ∀ i : Fin 10, i.val/2=1 → ∀ j : Fin 10,
      corePackedMul200 10 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock1

end
end RectangularH3.FortyEight.SmallWide.Certificate19W200

namespace RectangularH3.FortyEight.SmallWide.Certificate19W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock1 :
    ∀ i : Fin 10, i.val/2=1 → ∀ j : Fin 10,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 10) (Fin 10) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock1

end
end RectangularH3.FortyEight.SmallWide.Certificate19W200

namespace RectangularH3.FortyEight.SmallWide.Certificate19W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock2 :
    ∀ i : Fin 10, i.val/2=2 → ∀ j : Fin 10,
      corePackedMul200 10 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock2

end
end RectangularH3.FortyEight.SmallWide.Certificate19W200

namespace RectangularH3.FortyEight.SmallWide.Certificate19W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock2 :
    ∀ i : Fin 10, i.val/2=2 → ∀ j : Fin 10,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 10) (Fin 10) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock2

end
end RectangularH3.FortyEight.SmallWide.Certificate19W200

namespace RectangularH3.FortyEight.SmallWide.Certificate19W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock3 :
    ∀ i : Fin 10, i.val/2=3 → ∀ j : Fin 10,
      corePackedMul200 10 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock3

end
end RectangularH3.FortyEight.SmallWide.Certificate19W200

namespace RectangularH3.FortyEight.SmallWide.Certificate19W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock3 :
    ∀ i : Fin 10, i.val/2=3 → ∀ j : Fin 10,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 10) (Fin 10) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock3

end
end RectangularH3.FortyEight.SmallWide.Certificate19W200

namespace RectangularH3.FortyEight.SmallWide.Certificate19W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock4 :
    ∀ i : Fin 10, i.val/2=4 → ∀ j : Fin 10,
      corePackedMul200 10 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock4

end
end RectangularH3.FortyEight.SmallWide.Certificate19W200

namespace RectangularH3.FortyEight.SmallWide.Certificate19W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock4 :
    ∀ i : Fin 10, i.val/2=4 → ∀ j : Fin 10,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 10) (Fin 10) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock4

end
end RectangularH3.FortyEight.SmallWide.Certificate19W200
