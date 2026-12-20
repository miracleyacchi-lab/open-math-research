import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

def allocOwnerNext (a r i : ℕ) : ℕ := ((i+1)*r)/a-(i*r)/a
def allocClassNext (a b r i : ℕ) : ℕ :=
  allocOwnerNext a r i + allocOwnerNext a r ((i+1)%a)-b
def allocPriorNext (a g : ℕ) : ℕ := (g+a-1)%a
def allocWidthNext (a b r g : ℕ) : ℕ :=
  a+b+1-allocOwnerNext a r g-allocOwnerNext a r (allocPriorNext a g)
def allocReadNext (arr : List (ℕ × ℕ × ℕ)) (i g : ℕ) : ℕ :=
  ((arr.find? fun e => decide (e.1 = i ∧ e.2.1 = g)).map fun e => e.2.2).getD 0
def allocQtyNext (a b r : ℕ) (arr : List (ℕ × ℕ × ℕ)) (d g : ℕ) : ℕ :=
  ∑ i : Fin a, if allocClassNext a b r i = d then allocReadNext arr i g else 0

def allocReceiptNext (a b r : ℕ) (arr : List (ℕ × ℕ × ℕ)) : Prop :=
  r = (a*b*(a+b+1)+(2*(a+b)-1)-1)/(2*(a+b)-1) ∧
  (∀ i : Fin a,
    allocClassNext a b r i < 3 ∧
    (∑ g : Fin a, allocReadNext arr i g) = allocOwnerNext a r i ∧
    ∀ g : Fin a, 0 < allocReadNext arr i g →
      i ≠ g ∧ (i.val+1)%a ≠ g.val ∧ allocClassNext a b r i+1 ≤ allocReadNext arr i g) ∧
  ∀ g : Fin a,
    let M := allocOwnerNext a r g
    let V := allocOwnerNext a r (allocPriorNext a g)
    let e := allocWidthNext a b r g
    M ≤ b ∧ b ≤ M+V ∧ 5 ≤ e ∧
    (∑ d : Fin 3, (d.val+1)*((allocQtyNext a b r arr d g + e-1)/e)) ≤ b-M ∧
    (b-M)*e+M+V ≤ r+∑ d : Fin 3, d.val*allocQtyNext a b r arr d g

instance allocReceiptNext_decidable (a b r : ℕ) (arr : List (ℕ × ℕ × ℕ)) :
    Decidable (allocReceiptNext a b r arr) := by unfold allocReceiptNext; infer_instance

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
def pilotAlloc_9_10 : List (ℕ × ℕ × ℕ) := [(0,2,5), (1,3,5), (2,1,6), (3,5,5), (4,7,6), (5,0,5), (6,0,2), (6,1,4), (7,3,2), (7,5,3), (8,1,4), (8,7,2)]
theorem pilotReceipt_9_10 : allocReceiptNext 9 10 49 pilotAlloc_9_10 := by decide +kernel
#print axioms pilotReceipt_9_10
def pilotAlloc_9_18 : List (ℕ × ℕ × ℕ) := [(0,4,9), (1,6,10), (2,4,5), (2,5,4), (3,2,8), (3,7,2), (4,1,5), (4,3,4), (5,0,5), (5,3,2), (5,7,3), (6,0,7), (6,5,2), (7,0,7), (7,2,3), (8,1,6), (8,6,4)]
theorem pilotReceipt_9_18 : allocReceiptNext 9 18 86 pilotAlloc_9_18 := by decide +kernel
#print axioms pilotReceipt_9_18
def pilotAlloc_9_19 : List (ℕ × ℕ × ℕ) := [(0,6,10), (1,7,10), (2,0,2), (2,4,4), (2,5,4), (3,0,10), (4,0,10), (5,0,10), (6,4,10), (7,1,5), (7,2,5), (8,3,5), (8,4,3), (8,5,3)]
theorem pilotReceipt_9_19 : allocReceiptNext 9 19 91 pilotAlloc_9_19 := by decide +kernel
#print axioms pilotReceipt_9_19
def pilotAlloc_9_23 : List (ℕ × ℕ × ℕ) := [(0,5,12), (1,6,12), (2,7,12), (3,0,4), (3,2,4), (3,5,2), (3,6,2), (4,0,10), (4,7,2), (5,0,10), (5,4,2), (6,2,12), (7,1,7), (7,2,5), (8,3,7), (8,4,6)]
theorem pilotReceipt_9_23 : allocReceiptNext 9 23 109 pilotAlloc_9_23 := by decide +kernel
#print axioms pilotReceipt_9_23
end RectangularH3.EarlyTransport46
