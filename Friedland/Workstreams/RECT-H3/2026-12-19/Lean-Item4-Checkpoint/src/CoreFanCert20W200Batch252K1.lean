import CoreFanCert20W200Data
import CoreFanCert20W200Raw


namespace RectangularH3.FortyEight.SmallWide.Certificate20W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock6 :
    ∀ i : Fin 15, i.val/2=6 → ∀ j : Fin 15,
      corePackedMul200 15 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock6

end
end RectangularH3.FortyEight.SmallWide.Certificate20W200

namespace RectangularH3.FortyEight.SmallWide.Certificate20W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock6 :
    ∀ i : Fin 15, i.val/2=6 → ∀ j : Fin 15,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 15) (Fin 15) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock6

end
end RectangularH3.FortyEight.SmallWide.Certificate20W200

namespace RectangularH3.FortyEight.SmallWide.Certificate20W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock7 :
    ∀ i : Fin 15, i.val/2=7 → ∀ j : Fin 15,
      corePackedMul200 15 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock7

end
end RectangularH3.FortyEight.SmallWide.Certificate20W200

namespace RectangularH3.FortyEight.SmallWide.Certificate20W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock7 :
    ∀ i : Fin 15, i.val/2=7 → ∀ j : Fin 15,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 15) (Fin 15) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock7

end
end RectangularH3.FortyEight.SmallWide.Certificate20W200
