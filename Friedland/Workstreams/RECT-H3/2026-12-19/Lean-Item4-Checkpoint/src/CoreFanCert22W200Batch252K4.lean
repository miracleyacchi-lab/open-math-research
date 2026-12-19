import CoreFanCert22W200Data
import CoreFanCert22W200Raw


namespace RectangularH3.FortyEight.SmallWide.Certificate22W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock16 :
    ∀ i : Fin 48, i.val/2=16 → ∀ j : Fin 48,
      corePackedMul200 48 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock16

end
end RectangularH3.FortyEight.SmallWide.Certificate22W200

namespace RectangularH3.FortyEight.SmallWide.Certificate22W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock16 :
    ∀ i : Fin 48, i.val/2=16 → ∀ j : Fin 48,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 48) (Fin 48) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock16

end
end RectangularH3.FortyEight.SmallWide.Certificate22W200

namespace RectangularH3.FortyEight.SmallWide.Certificate22W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock17 :
    ∀ i : Fin 48, i.val/2=17 → ∀ j : Fin 48,
      corePackedMul200 48 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock17

end
end RectangularH3.FortyEight.SmallWide.Certificate22W200

namespace RectangularH3.FortyEight.SmallWide.Certificate22W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock17 :
    ∀ i : Fin 48, i.val/2=17 → ∀ j : Fin 48,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 48) (Fin 48) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock17

end
end RectangularH3.FortyEight.SmallWide.Certificate22W200

namespace RectangularH3.FortyEight.SmallWide.Certificate22W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock18 :
    ∀ i : Fin 48, i.val/2=18 → ∀ j : Fin 48,
      corePackedMul200 48 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock18

end
end RectangularH3.FortyEight.SmallWide.Certificate22W200

namespace RectangularH3.FortyEight.SmallWide.Certificate22W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock18 :
    ∀ i : Fin 48, i.val/2=18 → ∀ j : Fin 48,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 48) (Fin 48) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock18

end
end RectangularH3.FortyEight.SmallWide.Certificate22W200

namespace RectangularH3.FortyEight.SmallWide.Certificate22W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock19 :
    ∀ i : Fin 48, i.val/2=19 → ∀ j : Fin 48,
      corePackedMul200 48 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock19

end
end RectangularH3.FortyEight.SmallWide.Certificate22W200

namespace RectangularH3.FortyEight.SmallWide.Certificate22W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock19 :
    ∀ i : Fin 48, i.val/2=19 → ∀ j : Fin 48,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 48) (Fin 48) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock19

end
end RectangularH3.FortyEight.SmallWide.Certificate22W200
