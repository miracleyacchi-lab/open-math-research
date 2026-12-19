import CoreFanCert02W200Data
import CoreFanCert02W200Raw


namespace RectangularH3.FortyEight.SmallWide.Certificate02W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock6 :
    ∀ i : Fin 21, i.val/2=6 → ∀ j : Fin 21,
      corePackedMul200 21 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock6

end
end RectangularH3.FortyEight.SmallWide.Certificate02W200

namespace RectangularH3.FortyEight.SmallWide.Certificate02W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock6 :
    ∀ i : Fin 21, i.val/2=6 → ∀ j : Fin 21,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 21) (Fin 21) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock6

end
end RectangularH3.FortyEight.SmallWide.Certificate02W200

namespace RectangularH3.FortyEight.SmallWide.Certificate02W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock7 :
    ∀ i : Fin 21, i.val/2=7 → ∀ j : Fin 21,
      corePackedMul200 21 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock7

end
end RectangularH3.FortyEight.SmallWide.Certificate02W200

namespace RectangularH3.FortyEight.SmallWide.Certificate02W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock7 :
    ∀ i : Fin 21, i.val/2=7 → ∀ j : Fin 21,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 21) (Fin 21) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock7

end
end RectangularH3.FortyEight.SmallWide.Certificate02W200

namespace RectangularH3.FortyEight.SmallWide.Certificate02W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock8 :
    ∀ i : Fin 21, i.val/2=8 → ∀ j : Fin 21,
      corePackedMul200 21 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock8

end
end RectangularH3.FortyEight.SmallWide.Certificate02W200

namespace RectangularH3.FortyEight.SmallWide.Certificate02W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock8 :
    ∀ i : Fin 21, i.val/2=8 → ∀ j : Fin 21,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 21) (Fin 21) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock8

end
end RectangularH3.FortyEight.SmallWide.Certificate02W200

namespace RectangularH3.FortyEight.SmallWide.Certificate02W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock9 :
    ∀ i : Fin 21, i.val/2=9 → ∀ j : Fin 21,
      corePackedMul200 21 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock9

end
end RectangularH3.FortyEight.SmallWide.Certificate02W200

namespace RectangularH3.FortyEight.SmallWide.Certificate02W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock9 :
    ∀ i : Fin 21, i.val/2=9 → ∀ j : Fin 21,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 21) (Fin 21) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock9

end
end RectangularH3.FortyEight.SmallWide.Certificate02W200

namespace RectangularH3.FortyEight.SmallWide.Certificate02W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock10 :
    ∀ i : Fin 21, i.val/2=10 → ∀ j : Fin 21,
      corePackedMul200 21 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock10

end
end RectangularH3.FortyEight.SmallWide.Certificate02W200

namespace RectangularH3.FortyEight.SmallWide.Certificate02W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock10 :
    ∀ i : Fin 21, i.val/2=10 → ∀ j : Fin 21,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 21) (Fin 21) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock10

end
end RectangularH3.FortyEight.SmallWide.Certificate02W200
