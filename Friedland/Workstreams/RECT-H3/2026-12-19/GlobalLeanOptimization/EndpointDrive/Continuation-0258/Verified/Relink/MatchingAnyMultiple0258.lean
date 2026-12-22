import SmallDeficitMatching0258

namespace RectangularH3.Backwards107

/-- For a genuinely strict rectangle, the critical ceiling and E=tL
    already force the two owner-fit inequalities. No width restriction. -/
theorem matching_hit_any_deficit_multiple0258 {a b c t : Nat} (hs : Strict a b c)
    (hE : deficit a b c=t*L a b) : allBoundaryMatchingHit0702 a b c := by
  let r := expected a b c
  have hRange : 0<r ∧ r<a*b := strict_rank_range0143 hs
  have hbpos : 0<b := by have := hs.first; have := hs.ordered₁; omega
  have hbL : b≤L a b := by unfold L; have := hs.first; omega
  have hLpos : 0<L a b := by omega
  have he : a*b-r=t*L a b := hE
  have hu := ((small_deficit_plateau_interval0143 hs hRange.1 hRange.2).mp (rfl : expected a b c=r)).2
  have hw := (Nat.le_div_iff_mul_le (by omega : 0<a*b-r)).mp hu
  rw [he,show c*(t*L a b)=(c*t)*L a b by ring] at hw
  have ht : c*t≤r := Nat.le_of_mul_le_mul_right hw hLpos
  have hbc : b≤c := Nat.le_of_lt hs.ordered₂
  have h1 : b*t≤c*t := Nat.mul_le_mul_right _ hbc
  have h2 : b*t≤t*L a b := by rw [Nat.mul_comm t (L a b)]; exact Nat.mul_le_mul_right _ hbL
  have h3 : 2*t*b=b*t+b*t := by ring
  have hf : (2*t)*b≤a*b := by rw [h3]; omega
  have ha : 2*t≤a := Nat.le_of_mul_le_mul_right hf hbpos
  exact matching_hit_deficit_multiple0258 hs ha (ha.trans hs.ordered₁) hE

theorem grid_any_deficit_multiple0258 {a b c t : Nat} (hs : Strict a b c)
    (hE : deficit a b c=t*L a b) : GridSpan a b c (expected a b c) :=
  all_boundary_matching_valid_0702 hs (matching_hit_any_deficit_multiple0258 hs hE)

#print axioms matching_hit_any_deficit_multiple0258
#print axioms grid_any_deficit_multiple0258
end RectangularH3.Backwards107
