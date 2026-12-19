import CoreFanCert23W200Data
import CoreFanCert23W200Raw


namespace RectangularH3.FortyEight.SmallWide.Certificate23W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock4 :
    ∀ i : Fin 40, i.val/2=4 → ∀ j : Fin 40,
      corePackedMul200 40 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock4

end
end RectangularH3.FortyEight.SmallWide.Certificate23W200

namespace RectangularH3.FortyEight.SmallWide.Certificate23W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock4 :
    ∀ i : Fin 40, i.val/2=4 → ∀ j : Fin 40,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 40) (Fin 40) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock4

end
end RectangularH3.FortyEight.SmallWide.Certificate23W200

namespace RectangularH3.FortyEight.SmallWide.Certificate23W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock5 :
    ∀ i : Fin 40, i.val/2=5 → ∀ j : Fin 40,
      corePackedMul200 40 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock5

end
end RectangularH3.FortyEight.SmallWide.Certificate23W200

namespace RectangularH3.FortyEight.SmallWide.Certificate23W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock5 :
    ∀ i : Fin 40, i.val/2=5 → ∀ j : Fin 40,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 40) (Fin 40) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock5

end
end RectangularH3.FortyEight.SmallWide.Certificate23W200

namespace RectangularH3.FortyEight.SmallWide.Certificate23W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock6 :
    ∀ i : Fin 40, i.val/2=6 → ∀ j : Fin 40,
      corePackedMul200 40 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock6

end
end RectangularH3.FortyEight.SmallWide.Certificate23W200

namespace RectangularH3.FortyEight.SmallWide.Certificate23W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock6 :
    ∀ i : Fin 40, i.val/2=6 → ∀ j : Fin 40,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 40) (Fin 40) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock6

end
end RectangularH3.FortyEight.SmallWide.Certificate23W200

namespace RectangularH3.FortyEight.SmallWide.Certificate23W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock7 :
    ∀ i : Fin 40, i.val/2=7 → ∀ j : Fin 40,
      corePackedMul200 40 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock7

end
end RectangularH3.FortyEight.SmallWide.Certificate23W200

namespace RectangularH3.FortyEight.SmallWide.Certificate23W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock7 :
    ∀ i : Fin 40, i.val/2=7 → ∀ j : Fin 40,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 40) (Fin 40) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock7

end
end RectangularH3.FortyEight.SmallWide.Certificate23W200
