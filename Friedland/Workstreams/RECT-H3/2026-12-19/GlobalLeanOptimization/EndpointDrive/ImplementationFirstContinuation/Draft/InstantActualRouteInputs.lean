import InstantEarlyConsumer
import InstantLargeFirstRoute
import InstantUpper47LateConsumer

namespace RectangularH3.InstantActualRouteInputs

theorem early_long_divisible_grid {a b c : Nat} (h : Strict a b c)
    (hlo : L a b ≤ c) (_hhi : c ≤ L a b + 4)
    (hd : a ∣ expected a b c ∨ b ∣ expected a b c) :
    GridSpan a b c (expected a b c) :=
  Centered.grid_without_masks_if_divisible h hlo hd

theorem braid_long_divisible_grid {a b c : Nat} (h : Strict a b c)
    (_ha : 25 ≤ a) (_ha' : a ≤ 47) (_hb : 4 * a ≤ b) (_hb' : b < 400 * a)
    (hlo : L a b + 5 ≤ c) (_hhi : c ≤ L a b + b)
    (hd : a ∣ expected a b c ∨ b ∣ expected a b c) :
    GridSpan a b c (expected a b c) :=
  Centered.grid_without_masks_if_divisible h (by omega) hd

theorem early_actual_13_67_80 : GridSpan 13 67 80 (expected 13 67 80) := by
  apply early_long_divisible_grid
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide

theorem large_first_actual_48_49_122 : GridSpan 48 49 122 (expected 48 49 122) := by
  apply Centered.grid_without_masks_if_divisible
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · decide
  · decide

theorem braid_actual_25_100_128 : GridSpan 25 100 128 (expected 25 100 128) := by
  apply braid_long_divisible_grid
  · exact ⟨by decide, by decide, by decide, by decide⟩
  all_goals decide

#print axioms early_actual_13_67_80
#print axioms large_first_actual_48_49_122
#print axioms braid_actual_25_100_128
end RectangularH3.InstantActualRouteInputs
