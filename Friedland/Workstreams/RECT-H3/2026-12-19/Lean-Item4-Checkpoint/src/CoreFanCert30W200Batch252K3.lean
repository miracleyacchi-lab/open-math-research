import CoreFanCert30W200Data
import CoreFanCert30W200Raw


namespace RectangularH3.FortyEight.SmallWide.Certificate30W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock12 :
    ∀ i : Fin 30, i.val/2=12 → ∀ j : Fin 30,
      corePackedMul200 30 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock12

end
end RectangularH3.FortyEight.SmallWide.Certificate30W200

namespace RectangularH3.FortyEight.SmallWide.Certificate30W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock12 :
    ∀ i : Fin 30, i.val/2=12 → ∀ j : Fin 30,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 30) (Fin 30) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock12

end
end RectangularH3.FortyEight.SmallWide.Certificate30W200

namespace RectangularH3.FortyEight.SmallWide.Certificate30W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock13 :
    ∀ i : Fin 30, i.val/2=13 → ∀ j : Fin 30,
      corePackedMul200 30 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock13

end
end RectangularH3.FortyEight.SmallWide.Certificate30W200

namespace RectangularH3.FortyEight.SmallWide.Certificate30W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock13 :
    ∀ i : Fin 30, i.val/2=13 → ∀ j : Fin 30,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 30) (Fin 30) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock13

end
end RectangularH3.FortyEight.SmallWide.Certificate30W200

namespace RectangularH3.FortyEight.SmallWide.Certificate30W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock14 :
    ∀ i : Fin 30, i.val/2=14 → ∀ j : Fin 30,
      corePackedMul200 30 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock14

end
end RectangularH3.FortyEight.SmallWide.Certificate30W200

namespace RectangularH3.FortyEight.SmallWide.Certificate30W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock14 :
    ∀ i : Fin 30, i.val/2=14 → ∀ j : Fin 30,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 30) (Fin 30) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock14

end
end RectangularH3.FortyEight.SmallWide.Certificate30W200
