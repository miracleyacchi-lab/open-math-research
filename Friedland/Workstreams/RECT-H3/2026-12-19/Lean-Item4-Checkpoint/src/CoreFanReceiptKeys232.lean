import CoreFanCatalog230

/-! Exact order of the pinned receipt pack. This verifies key coverage
only, and deliberately does not assert that the rank proofs are present. -/
namespace RectangularH3.FortyEight.SmallWide

def fanReceiptKeys232 : List FanKey230 := [
  ⟨9,6,1,3,1,3,false⟩,
  ⟨9,6,1,3,1,3,true⟩,
  ⟨9,6,1,3,2,7,false⟩,
  ⟨9,6,2,7,1,3,false⟩,
  ⟨9,6,2,7,2,7,false⟩,
  ⟨9,6,2,7,2,7,true⟩,
  ⟨9,6,2,7,1,4,false⟩,
  ⟨9,6,1,4,2,7,false⟩,
  ⟨9,6,1,4,1,4,false⟩,
  ⟨9,6,1,4,1,4,true⟩,
  ⟨12,7,1,4,1,4,false⟩,
  ⟨12,7,1,4,1,4,true⟩,
  ⟨12,7,1,4,2,9,false⟩,
  ⟨12,7,2,9,1,4,false⟩,
  ⟨12,7,2,9,2,9,false⟩,
  ⟨12,7,2,9,2,9,true⟩,
  ⟨12,7,2,9,1,5,false⟩,
  ⟨12,7,1,5,2,9,false⟩,
  ⟨12,7,1,5,1,5,false⟩,
  ⟨12,7,1,5,1,5,true⟩,
  ⟨14,8,1,5,1,5,false⟩,
  ⟨14,8,1,5,1,5,true⟩,
  ⟨14,8,1,5,3,16,false⟩,
  ⟨14,8,3,16,1,5,false⟩,
  ⟨14,8,3,16,3,16,false⟩,
  ⟨14,8,3,16,3,16,true⟩,
  ⟨14,8,3,16,2,11,false⟩,
  ⟨14,8,2,11,3,16,false⟩,
  ⟨14,8,2,11,2,11,false⟩,
  ⟨14,8,2,11,2,11,true⟩,
  ⟨14,8,2,11,1,6,false⟩,
  ⟨14,8,1,6,2,11,false⟩,
  ⟨14,8,1,6,1,6,false⟩,
  ⟨14,8,1,6,1,6,true⟩,
  ⟨17,9,1,6,1,6,false⟩,
  ⟨17,9,1,6,1,6,true⟩,
  ⟨17,9,1,6,3,19,false⟩,
  ⟨17,9,3,19,1,6,false⟩,
  ⟨17,9,3,19,3,19,false⟩,
  ⟨17,9,3,19,3,19,true⟩,
  ⟨17,9,3,19,2,13,false⟩,
  ⟨17,9,2,13,3,19,false⟩,
  ⟨17,9,2,13,2,13,false⟩,
  ⟨17,9,2,13,2,13,true⟩,
  ⟨17,9,2,13,1,7,false⟩,
  ⟨17,9,1,7,2,13,false⟩,
  ⟨17,9,1,7,1,7,false⟩,
  ⟨17,9,1,7,1,7,true⟩,
  ⟨20,10,1,7,1,7,false⟩,
  ⟨20,10,1,7,1,7,true⟩,
  ⟨20,10,1,7,3,22,false⟩,
  ⟨20,10,3,22,1,7,false⟩,
  ⟨20,10,3,22,3,22,false⟩,
  ⟨20,10,3,22,3,22,true⟩,
  ⟨20,10,3,22,2,15,false⟩,
  ⟨20,10,2,15,3,22,false⟩,
  ⟨20,10,2,15,2,15,false⟩,
  ⟨20,10,2,15,2,15,true⟩,
  ⟨20,10,2,15,1,8,false⟩,
  ⟨20,10,1,8,2,15,false⟩,
  ⟨20,10,1,8,1,8,false⟩,
  ⟨20,10,1,8,1,8,true⟩,
  ⟨19,10,4,29,4,29,false⟩,
  ⟨19,10,4,29,4,29,true⟩,
  ⟨19,10,4,29,3,22,false⟩,
  ⟨19,10,3,22,4,29,false⟩,
  ⟨19,10,3,22,3,22,false⟩,
  ⟨19,10,3,22,3,22,true⟩,
  ⟨19,10,3,22,2,15,false⟩,
  ⟨19,10,2,15,3,22,false⟩,
  ⟨19,10,2,15,2,15,false⟩,
  ⟨19,10,2,15,2,15,true⟩,
  ⟨19,10,2,15,1,8,false⟩,
  ⟨19,10,1,8,2,15,false⟩,
  ⟨19,10,1,8,1,8,false⟩,
  ⟨19,10,1,8,1,8,true⟩
]

theorem fan_receipt_keys_exact232 (k : FanKey230) :
    k ∈ fanCatalog230 ↔ k ∈ fanReceiptKeys232 := by
  have hl : fanCatalog230.all (fun u => decide (u ∈ fanReceiptKeys232)) = true := by decide +kernel
  have hr : fanReceiptKeys232.all (fun u => decide (u ∈ fanCatalog230)) = true := by decide +kernel
  exact ⟨fun h => of_decide_eq_true (List.all_eq_true.mp hl k h),
    fun h => of_decide_eq_true (List.all_eq_true.mp hr k h)⟩

theorem fan_receipt_keys_length232 : fanReceiptKeys232.length = 76 := by decide +kernel

theorem fan_receipt_gate232 (G : FanKey230 → Prop)
    (cert : ∀ i : Fin fanReceiptKeys232.length, G (fanReceiptKeys232.get i))
    (k : FanKey230) (hk : k ∈ fanCatalog230) : G k := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((fan_receipt_keys_exact232 k).mp hk)
  rw [← hi]
  exact cert i

#print axioms fan_receipt_keys_exact232
#print axioms fan_receipt_gate232
end RectangularH3.FortyEight.SmallWide
