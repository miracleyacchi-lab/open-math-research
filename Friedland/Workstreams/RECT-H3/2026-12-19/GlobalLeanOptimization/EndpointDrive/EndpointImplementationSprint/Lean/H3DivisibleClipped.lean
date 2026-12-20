import CenteredDivisibleIntervalEndpoint

namespace RectangularH3

/-- All ranks in a clipped fixed-deficit interval share the same divisibility
certificate. The clip enforces the actual strict format by construction. -/
theorem grid_long_divisible_fixed_deficit {a b c E lo hi : ℕ}
    (ha : 4 ≤ a) (hab : a ≤ b) (hE : 0 < E)
    (hd : a ∣ E ∨ b ∣ E)
    (hlo : max (max (b+1) (max (L a b) lo))
      (a*b*L a b/(E+1)-L a b+1) ≤ c)
    (hhi : c ≤ min (min ((a-1)*(b-1)-1) hi)
      (a*b*L a b/E - L a b)) :
    GridSpan a b c (expected a b c) := by
  have hlow := (le_max_left _ _).trans hlo
  have hL : L a b ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hlow)
  have hbc : b < c := (le_max_left _ _).trans hlow
  have hU := (hhi.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hPos : 0 < (a-1)*(b-1) := Nat.mul_pos (by omega) (by omega)
  have hs : Strict a b c := ⟨ha, hab, hbc, by omega⟩
  exact Centered.grid_of_divisible_clipped_interval hs hL hE hd hlo hhi

/-- The divisible BRAID interval has an actual witness for every integer c in
its clip, not just at a preselected representative. -/
theorem grid_braid_divisible_fixed_deficit {a b c E : ℕ}
    (ha : 25 ≤ a) (hab : a ≤ b) (hE : 0 < E)
    (hd : a ∣ E ∨ b ∣ E)
    (hlo : max (max (b+1) (L a b+5)) (a*b*L a b/(E+1)-L a b+1) ≤ c)
    (hhi : c ≤ min (min ((a-1)*(b-1)-1) (L a b+b))
      (a*b*L a b/E-L a b)) :
    GridSpan a b c (expected a b c) := by
  apply grid_long_divisible_fixed_deficit (lo:=L a b+5) (hi:=L a b+b)
    (by omega) hab hE hd _ hhi
  simpa only [max_eq_right (show L a b ≤ L a b+5 by omega)] using hlo

end RectangularH3

#print axioms RectangularH3.grid_long_divisible_fixed_deficit
#print axioms RectangularH3.grid_braid_divisible_fixed_deficit
