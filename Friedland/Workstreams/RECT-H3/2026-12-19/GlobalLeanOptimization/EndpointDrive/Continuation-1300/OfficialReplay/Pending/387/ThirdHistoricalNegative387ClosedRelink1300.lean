import ThirdFiniteAllocationGridLatestRestoredRelink1300
import ThirdHistoricalNegative387ClassifierRelink1300
import ThirdNegativeFourNext
import Init.Data.List.Sort.Lemmas

namespace RectangularH3.EarlyTransport46
open RectangularH3.ThirdGapRecovered

def historicalOldKeys : List (ℕ × ℕ) :=
  thirdAllocationPacksLatestNext.flatMap (fun p => p.rows.map (fun x => (p.a, x.1)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 22000000 in
theorem historical_old_keys_perm :
    List.Perm historicalOldKeys (historicalNegative.filter (fun q => hit actualMasks q.1 q.2)) := by
  decide +kernel

theorem historical_old_grid {a b : ℕ}
    (hc : (a,b) ∈ historicalNegative) (hm : hit actualMasks a b = true) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  have ha : (a,b) ∈ historicalOldKeys :=
    historical_old_keys_perm.mem_iff.mpr (List.mem_filter.mpr ⟨hc,hm⟩)
  obtain ⟨p,hp,hm'⟩ := List.mem_flatMap.mp ha
  obtain ⟨x,hx,he⟩ := List.mem_map.mp hm'
  exact third_finite_grid_latest_next ⟨p,hp,congrArg Prod.fst he,x,hx,congrArg Prod.snd he⟩

theorem historical_negative_387_closed {a b : ℕ}
    (hc : (a,b) ∈ historicalNegative) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) :=
  historical_negative_387_of_old_and_four_next historical_old_grid
    RectangularH3.third_grid_13_27_41_next RectangularH3.third_grid_14_49_64_next
    RectangularH3.third_grid_15_31_47_next RectangularH3.third_grid_18_37_56_next hc

end RectangularH3.EarlyTransport46
