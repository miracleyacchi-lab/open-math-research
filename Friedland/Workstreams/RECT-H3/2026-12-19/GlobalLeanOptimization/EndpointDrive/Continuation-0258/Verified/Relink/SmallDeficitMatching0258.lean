import SmallDeficitCanonical0225
import OfficialAfterAllBoundaryMatching0702

namespace RectangularH3.Backwards107

/-- The actual ancestor Matching hit: the exact ceiling provides enough
    identical-rank marks for t simultaneous owners whenever E=tL. -/
theorem matching_hit_deficit_multiple0258 {a b c t : Nat} (hs : Strict a b c)
    (hat : 2*t≤a) (hbt : 2*t≤b) (hE : deficit a b c=t*L a b) :
    allBoundaryMatchingHit0702 a b c := by
  let r := expected a b c
  have hRange : 0<r ∧ r<a*b := strict_rank_range0143 hs
  have hcpos : 0<c := by have := hs.ordered₂; omega
  have hLpos : 0<L a b := by unfold L; have := hs.first; omega
  have he : a*b-r=t*L a b := hE
  have hu := ((small_deficit_plateau_interval0143 hs hRange.1 hRange.2).mp (rfl : expected a b c=r)).2
  have hw := (Nat.le_div_iff_mul_le (by omega : 0<a*b-r)).mp hu
  rw [he,show c*(t*L a b)=(c*t)*L a b by ring] at hw
  have ht : c*t≤r := Nat.le_of_mul_le_mul_right hw hLpos
  change Boundary.Matching.Covers a b c
  apply Or.inl
  exact (Boundary.Matching.gate_iff_exists hcpos).mpr ⟨t,hat,hbt,ht,by omega⟩

theorem grid_deficit_multiple0258 {a b c t : Nat} (hs : Strict a b c)
    (hat : 2*t≤a) (hbt : 2*t≤b) (hE : deficit a b c=t*L a b) :
    GridSpan a b c (expected a b c) :=
  all_boundary_matching_valid_0702 hs (matching_hit_deficit_multiple0258 hs hat hbt hE)

theorem matching_hit_small_deficit_multiple0258 {a b c t : Nat} (hs : Strict a b c)
    (hSmall : deficit a b c≤3*b) (hE : deficit a b c=t*L a b) :
    allBoundaryMatchingHit0702 a b c := by
  have ht : t≤2 := by
    by_contra! h
    have hbL : b+2≤L a b := by unfold L; have := hs.first; omega
    have hx : 3*(b+2)≤t*L a b := Nat.mul_le_mul h hbL
    omega
  exact matching_hit_deficit_multiple0258 hs (by have := hs.first;omega)
    (by have := hs.first;have := hs.ordered₁;omega) hE

#print axioms matching_hit_deficit_multiple0258
#print axioms grid_deficit_multiple0258
#print axioms matching_hit_small_deficit_multiple0258
end RectangularH3.Backwards107
