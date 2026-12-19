import CoreFanCert15W200Data
import CoreFanCert15W200Raw


namespace RectangularH3.FortyEight.SmallWide.Certificate15W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock20 :
    ∀ i : Fin 45, i.val/2=20 → ∀ j : Fin 45,
      corePackedMul200 45 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock20

end
end RectangularH3.FortyEight.SmallWide.Certificate15W200

namespace RectangularH3.FortyEight.SmallWide.Certificate15W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock20 :
    ∀ i : Fin 45, i.val/2=20 → ∀ j : Fin 45,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 45) (Fin 45) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock20

end
end RectangularH3.FortyEight.SmallWide.Certificate15W200

namespace RectangularH3.FortyEight.SmallWide.Certificate15W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock21 :
    ∀ i : Fin 45, i.val/2=21 → ∀ j : Fin 45,
      corePackedMul200 45 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock21

end
end RectangularH3.FortyEight.SmallWide.Certificate15W200

namespace RectangularH3.FortyEight.SmallWide.Certificate15W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock21 :
    ∀ i : Fin 45, i.val/2=21 → ∀ j : Fin 45,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 45) (Fin 45) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock21

end
end RectangularH3.FortyEight.SmallWide.Certificate15W200

namespace RectangularH3.FortyEight.SmallWide.Certificate15W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock22 :
    ∀ i : Fin 45, i.val/2=22 → ∀ j : Fin 45,
      corePackedMul200 45 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock22

end
end RectangularH3.FortyEight.SmallWide.Certificate15W200

namespace RectangularH3.FortyEight.SmallWide.Certificate15W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock22 :
    ∀ i : Fin 45, i.val/2=22 → ∀ j : Fin 45,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 45) (Fin 45) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock22

end
end RectangularH3.FortyEight.SmallWide.Certificate15W200
