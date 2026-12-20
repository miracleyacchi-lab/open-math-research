import ThirdAllocationPacketDispatchNext
import ThirdAllocA9B0
import ThirdAllocA9B1
import ThirdAllocA9B2
import ThirdAllocA9B3
import ThirdAllocA10B0
import ThirdAllocA10B1
import ThirdAllocA10B2
import ThirdAllocA10B3
import ThirdAllocA10B4
import ThirdAllocA10B5
import ThirdAllocA10B6
import ThirdAllocA11B0
import ThirdAllocA11B1
import ThirdAllocA11B2
import ThirdAllocA11B3
import ThirdAllocA11B4
import ThirdAllocA12B0
import ThirdAllocA12B1
import ThirdAllocA12B2
import ThirdAllocA12B3
import ThirdAllocA12B4
import ThirdAllocA12B5
import ThirdAllocA12B6
import ThirdAllocA13B0
import ThirdAllocA13B1
import ThirdAllocA13B2
import ThirdAllocA14B0
import ThirdAllocA15B0Restored
import ThirdAllocA15B1Restored
import ThirdAllocA15B2Restored
import ThirdAllocA15B3
import ThirdAllocA16B0

namespace RectangularH3.EarlyTransport46

def thirdAllocationPacksLatestNext : List ThirdVerifiedAllocationPack := [
  ⟨9, allocationsA9B0, by decide, fun x hx => allocationsA9B0_receipt hx⟩,
  ⟨9, allocationsA9B1, by decide, fun x hx => allocationsA9B1_receipt hx⟩,
  ⟨9, allocationsA9B2, by decide, fun x hx => allocationsA9B2_receipt hx⟩,
  ⟨9, allocationsA9B3, by decide, fun x hx => allocationsA9B3_receipt hx⟩,
  ⟨10, allocationsA10B0, by decide, fun x hx => allocationsA10B0_receipt hx⟩,
  ⟨10, allocationsA10B1, by decide, fun x hx => allocationsA10B1_receipt hx⟩,
  ⟨10, allocationsA10B2, by decide, fun x hx => allocationsA10B2_receipt hx⟩,
  ⟨10, allocationsA10B3, by decide, fun x hx => allocationsA10B3_receipt hx⟩,
  ⟨10, allocationsA10B4, by decide, fun x hx => allocationsA10B4_receipt hx⟩,
  ⟨10, allocationsA10B5, by decide, fun x hx => allocationsA10B5_receipt hx⟩,
  ⟨10, allocationsA10B6, by decide, fun x hx => allocationsA10B6_receipt hx⟩,
  ⟨11, allocationsA11B0, by decide, fun x hx => allocationsA11B0_receipt hx⟩,
  ⟨11, allocationsA11B1, by decide, fun x hx => allocationsA11B1_receipt hx⟩,
  ⟨11, allocationsA11B2, by decide, fun x hx => allocationsA11B2_receipt hx⟩,
  ⟨11, allocationsA11B3, by decide, fun x hx => allocationsA11B3_receipt hx⟩,
  ⟨11, allocationsA11B4, by decide, fun x hx => allocationsA11B4_receipt hx⟩,
  ⟨12, allocationsA12B0, by decide, fun x hx => allocationsA12B0_receipt hx⟩,
  ⟨12, allocationsA12B1, by decide, fun x hx => allocationsA12B1_receipt hx⟩,
  ⟨12, allocationsA12B2, by decide, fun x hx => allocationsA12B2_receipt hx⟩,
  ⟨12, allocationsA12B3, by decide, fun x hx => allocationsA12B3_receipt hx⟩,
  ⟨12, allocationsA12B4, by decide, fun x hx => allocationsA12B4_receipt hx⟩,
  ⟨12, allocationsA12B5, by decide, fun x hx => allocationsA12B5_receipt hx⟩,
  ⟨12, allocationsA12B6, by decide, fun x hx => allocationsA12B6_receipt hx⟩,
  ⟨13, allocationsA13B0, by decide, fun x hx => allocationsA13B0_receipt hx⟩,
  ⟨13, allocationsA13B1, by decide, fun x hx => allocationsA13B1_receipt hx⟩,
  ⟨13, allocationsA13B2, by decide, fun x hx => allocationsA13B2_receipt hx⟩,
  ⟨14, allocationsA14B0, by decide, fun x hx => allocationsA14B0_receipt hx⟩,
  ⟨15, allocationsA15B0, by decide, fun x hx => allocationsA15B0_receipt hx⟩,
  ⟨15, allocationsA15B1, by decide, fun x hx => allocationsA15B1_receipt hx⟩,
  ⟨15, allocationsA15B2, by decide, fun x hx => allocationsA15B2_receipt hx⟩,
  ⟨15, allocationsA15B3, by decide, fun x hx => allocationsA15B3_receipt hx⟩,
  ⟨16, allocationsA16B0, by decide, fun x hx => allocationsA16B0_receipt hx⟩,
  ⟨9, [(10,49,pilotAlloc_9_10)], by decide, by
    intro x hx
    have he := List.mem_singleton.mp hx
    subst x
    exact pilotReceipt_9_10⟩,
  ⟨9, [(18,86,pilotAlloc_9_18)], by decide, by
    intro x hx
    have he := List.mem_singleton.mp hx
    subst x
    exact pilotReceipt_9_18⟩,
  ⟨9, [(19,91,pilotAlloc_9_19)], by decide, by
    intro x hx
    have he := List.mem_singleton.mp hx
    subst x
    exact pilotReceipt_9_19⟩,
  ⟨9, [(23,109,pilotAlloc_9_23)], by decide, by
    intro x hx
    have he := List.mem_singleton.mp hx
    subst x
    exact pilotReceipt_9_23⟩]

theorem third_finite_grid_latest_next {a b : ℕ}
    (h : ∃ p ∈ thirdAllocationPacksLatestNext, p.hit a b) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) :=
  grid_of_verified_alloc_packs_next thirdAllocationPacksLatestNext h

theorem third_allocation_checked_width_count_next :
    (thirdAllocationPacksLatestNext.map (fun p => p.rows.length)).sum = 223 := by
  decide +kernel

theorem third_grid_every_checked_row_next (p : ThirdVerifiedAllocationPack)
    (hp : p ∈ thirdAllocationPacksLatestNext)
    (x : ℕ × ℕ × List (ℕ × ℕ × ℕ)) (hx : x ∈ p.rows) :
    GridSpan p.a x.1 (p.a+x.1+1) (expected p.a x.1 (p.a+x.1+1)) :=
  third_finite_grid_latest_next ⟨p,hp,rfl,x,hx,rfl⟩

#print axioms third_finite_grid_latest_next
#print axioms third_allocation_checked_width_count_next
#print axioms third_grid_every_checked_row_next
end RectangularH3.EarlyTransport46
