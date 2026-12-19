import CoreFanCert23W200Data
import CoreFanCert23W200Raw


namespace RectangularH3.FortyEight.SmallWide.Certificate23W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock8 :
    ∀ i : Fin 40, i.val/2=8 → ∀ j : Fin 40,
      corePackedMul200 40 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock8

end
end RectangularH3.FortyEight.SmallWide.Certificate23W200

namespace RectangularH3.FortyEight.SmallWide.Certificate23W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock8 :
    ∀ i : Fin 40, i.val/2=8 → ∀ j : Fin 40,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 40) (Fin 40) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock8

end
end RectangularH3.FortyEight.SmallWide.Certificate23W200

namespace RectangularH3.FortyEight.SmallWide.Certificate23W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock9 :
    ∀ i : Fin 40, i.val/2=9 → ∀ j : Fin 40,
      corePackedMul200 40 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock9

end
end RectangularH3.FortyEight.SmallWide.Certificate23W200

namespace RectangularH3.FortyEight.SmallWide.Certificate23W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock9 :
    ∀ i : Fin 40, i.val/2=9 → ∀ j : Fin 40,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 40) (Fin 40) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock9

end
end RectangularH3.FortyEight.SmallWide.Certificate23W200

namespace RectangularH3.FortyEight.SmallWide.Certificate23W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock10 :
    ∀ i : Fin 40, i.val/2=10 → ∀ j : Fin 40,
      corePackedMul200 40 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock10

end
end RectangularH3.FortyEight.SmallWide.Certificate23W200

namespace RectangularH3.FortyEight.SmallWide.Certificate23W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock10 :
    ∀ i : Fin 40, i.val/2=10 → ∀ j : Fin 40,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 40) (Fin 40) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock10

end
end RectangularH3.FortyEight.SmallWide.Certificate23W200

namespace RectangularH3.FortyEight.SmallWide.Certificate23W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock11 :
    ∀ i : Fin 40, i.val/2=11 → ∀ j : Fin 40,
      corePackedMul200 40 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock11

end
end RectangularH3.FortyEight.SmallWide.Certificate23W200

namespace RectangularH3.FortyEight.SmallWide.Certificate23W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock11 :
    ∀ i : Fin 40, i.val/2=11 → ∀ j : Fin 40,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 40) (Fin 40) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock11

end
end RectangularH3.FortyEight.SmallWide.Certificate23W200
