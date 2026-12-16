import NarrowPass27A13
import NarrowPass27A14
import NarrowPass27A15
import NarrowPass27A16
import NarrowPass27A17
import NarrowPass27A18
import NarrowPay28A19
import NarrowPay28A20
import NarrowPay28A21
import NarrowPay28A22
import NarrowPay28A23
import NarrowPay28A24

/-! Only the residual keys from the six upper rows survive in this interface.
The individual arithmetic equalities needed for coverage are proved by
kernel reduction in the imported small modules. -/
namespace RectangularH3.SplitBatch27.Narrow
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

def todo28 : Nat → List Nat
  | 19 => todo19
  | 20 => todo20
  | 21 => todo21
  | 22 => todo22
  | 23 => todo23
  | 24 => todo24
  | _ => []

theorem paid_left {a : Nat} (ha : 13 ≤ a) (hb : a ≤ 18) : Sat (needed a) := by
  have H : a=13 ∨ a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl
  · exact all13
  · exact all14
  · exact all15
  · exact all16
  · exact all17
  · exact all18

theorem paid_right {a : Nat} (ha : 19 ≤ a) (hb : a ≤ 24) : Pay a (todo28 a) := by
  have H : a=19 ∨ a=20 ∨ a=21 ∨ a=22 ∨ a=23 ∨ a=24 := by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl
  · exact pay19
  · exact pay20
  · exact pay21
  · exact pay22
  · exact pay23
  · exact pay24

theorem residual_length :
    todo19.length + todo20.length + todo21.length + todo22.length +
    todo23.length + todo24.length = 48 := by decide

#print axioms paid_left
#print axioms paid_right
#print axioms residual_length
end RectangularH3.SplitBatch27.Narrow
