import ThirdAllocationPacketDispatchNext
import ThirdFiniteOverlapRecovered
import ThirdAllocA17B0
import ThirdAllocA17B1
import ThirdAllocA17B2
import ThirdAllocA17B3
import ThirdAllocA18B0
import ThirdAllocA18B1
import ThirdAllocA18B2
import ThirdAllocA19B0Relink1300
import ThirdAllocA19B1
import ThirdAllocA20B0
import ThirdAllocA20B1
import ThirdAllocA20B2
import ThirdAllocA21B0
import ThirdAllocA22B0
import ThirdAllocA22B1
import ThirdAllocA22B2
import ThirdAllocA23B0
import ThirdAllocA24B0
import ThirdAllocA24B1
import ThirdAllocA25B0
import ThirdAllocA26B0
import ThirdAllocA27B0
import ThirdAllocA29B0HistoricalJoin1300

namespace RectangularH3.EarlyTransport46

def thirdAllocationPacksResidualNext : List ThirdVerifiedAllocationPack := [
  ⟨17, allocationsA17B0, by decide, fun x hx => allocationsA17B0_receipt hx⟩,
  ⟨17, allocationsA17B1, by decide, fun x hx => allocationsA17B1_receipt hx⟩,
  ⟨17, allocationsA17B2, by decide, fun x hx => allocationsA17B2_receipt hx⟩,
  ⟨17, allocationsA17B3, by decide, fun x hx => allocationsA17B3_receipt hx⟩,
  ⟨18, allocationsA18B0, by decide, fun x hx => allocationsA18B0_receipt hx⟩,
  ⟨18, allocationsA18B1, by decide, fun x hx => allocationsA18B1_receipt hx⟩,
  ⟨18, allocationsA18B2, by decide, fun x hx => allocationsA18B2_receipt hx⟩,
  ⟨19, allocationsA19B0, by decide, fun x hx => allocationsA19B0_receipt hx⟩,
  ⟨19, allocationsA19B1, by decide, fun x hx => allocationsA19B1_receipt hx⟩,
  ⟨20, allocationsA20B0, by decide, fun x hx => allocationsA20B0_receipt hx⟩,
  ⟨20, allocationsA20B1, by decide, fun x hx => allocationsA20B1_receipt hx⟩,
  ⟨20, allocationsA20B2, by decide, fun x hx => allocationsA20B2_receipt hx⟩,
  ⟨21, allocationsA21B0, by decide, fun x hx => allocationsA21B0_receipt hx⟩,
  ⟨22, allocationsA22B0, by decide, fun x hx => allocationsA22B0_receipt hx⟩,
  ⟨22, allocationsA22B1, by decide, fun x hx => allocationsA22B1_receipt hx⟩,
  ⟨22, allocationsA22B2, by decide, fun x hx => allocationsA22B2_receipt hx⟩,
  ⟨23, allocationsA23B0, by decide, fun x hx => allocationsA23B0_receipt hx⟩,
  ⟨24, allocationsA24B0, by decide, fun x hx => allocationsA24B0_receipt hx⟩,
  ⟨24, allocationsA24B1, by decide, fun x hx => allocationsA24B1_receipt hx⟩,
  ⟨25, allocationsA25B0, by decide, fun x hx => allocationsA25B0_receipt hx⟩,
  ⟨26, allocationsA26B0, by decide, fun x hx => allocationsA26B0_receipt hx⟩,
  ⟨27, allocationsA27B0, by decide, fun x hx => allocationsA27B0_receipt hx⟩,
  ⟨29, allocationsA29B0, by decide, fun x hx => allocationsA29B0_receipt hx⟩
]

theorem third_finite_grid_residual_next {a b : ℕ}
    (h : ∃ p ∈ thirdAllocationPacksResidualNext, p.hit a b) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  obtain ⟨p, _, hp⟩ := h
  exact p.grid hp

#print axioms third_finite_grid_residual_next
open RectangularH3.ThirdGapRecovered
def thirdResidualArchivePairsNext : List (ℕ × ℕ) :=
  historicalNegative.filter (fun q => hit remainingMasks q.1 q.2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 22000000 in
theorem thirdResidualArchiveKeys_next :
    thirdAllocationPacksResidualNext.flatMap (fun p => p.rows.map (fun x => (p.a,x.1))) =
      thirdResidualArchivePairsNext := by rfl
theorem thirdResidualArchive_hit_next {a b : ℕ} (hc : (a,b) ∈ historicalNegative)
    (hr : hit remainingMasks a b = true) :
    ∃ p ∈ thirdAllocationPacksResidualNext, p.hit a b := by
  have hrow : (a,b) ∈ thirdResidualArchivePairsNext := List.mem_filter.mpr ⟨hc,hr⟩
  rw [← thirdResidualArchiveKeys_next] at hrow
  obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hrow
  obtain ⟨x,hx,he⟩ := List.mem_map.mp hm
  exact ⟨p,hp,congrArg Prod.fst he,x,hx,congrArg Prod.snd he⟩
theorem thirdResidualArchive_grid_next {a b : ℕ} (hc : (a,b) ∈ historicalNegative)
    (hr : hit remainingMasks a b = true) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) :=
  third_finite_grid_residual_next (thirdResidualArchive_hit_next hc hr)
end RectangularH3.EarlyTransport46
