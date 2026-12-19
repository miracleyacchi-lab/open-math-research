import CoreFanCert22W200Data
import CoreFanCert22W200Raw


namespace RectangularH3.FortyEight.SmallWide.Certificate22W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock20 :
    ∀ i : Fin 48, i.val/2=20 → ∀ j : Fin 48,
      corePackedMul200 48 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock20

end
end RectangularH3.FortyEight.SmallWide.Certificate22W200

namespace RectangularH3.FortyEight.SmallWide.Certificate22W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock20 :
    ∀ i : Fin 48, i.val/2=20 → ∀ j : Fin 48,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 48) (Fin 48) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock20

end
end RectangularH3.FortyEight.SmallWide.Certificate22W200

namespace RectangularH3.FortyEight.SmallWide.Certificate22W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock21 :
    ∀ i : Fin 48, i.val/2=21 → ∀ j : Fin 48,
      corePackedMul200 48 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock21

end
end RectangularH3.FortyEight.SmallWide.Certificate22W200

namespace RectangularH3.FortyEight.SmallWide.Certificate22W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock21 :
    ∀ i : Fin 48, i.val/2=21 → ∀ j : Fin 48,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 48) (Fin 48) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock21

end
end RectangularH3.FortyEight.SmallWide.Certificate22W200

namespace RectangularH3.FortyEight.SmallWide.Certificate22W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock22 :
    ∀ i : Fin 48, i.val/2=22 → ∀ j : Fin 48,
      corePackedMul200 48 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock22

end
end RectangularH3.FortyEight.SmallWide.Certificate22W200

namespace RectangularH3.FortyEight.SmallWide.Certificate22W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock22 :
    ∀ i : Fin 48, i.val/2=22 → ∀ j : Fin 48,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 48) (Fin 48) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock22

end
end RectangularH3.FortyEight.SmallWide.Certificate22W200

namespace RectangularH3.FortyEight.SmallWide.Certificate22W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock23 :
    ∀ i : Fin 48, i.val/2=23 → ∀ j : Fin 48,
      corePackedMul200 48 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock23

end
end RectangularH3.FortyEight.SmallWide.Certificate22W200

namespace RectangularH3.FortyEight.SmallWide.Certificate22W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock23 :
    ∀ i : Fin 48, i.val/2=23 → ∀ j : Fin 48,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 48) (Fin 48) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock23

end
end RectangularH3.FortyEight.SmallWide.Certificate22W200
