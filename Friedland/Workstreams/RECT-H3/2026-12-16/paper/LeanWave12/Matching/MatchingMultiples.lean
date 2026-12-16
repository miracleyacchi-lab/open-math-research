import MatchingCovers

namespace RectangularH3.Boundary.Matching
open scoped Nat

/-- In the actual strict format the capacity bound for complete
third slices forces that their two-dimensional blocks fit. -/
theorem third_owners_fit {a b c t : ℕ} (hs : Strict a b c)
    (hslots : c*t≤expected a b c) : 2*t≤a := by
  let p := (a*c+1)/2
  have ha := hs.first
  have hbc := hs.ordered₂
  have hb := hs.ordered₁
  have hc : 1<c := by omega
  have hD : 0<a+b+c-2 := by omega
  have ht : a*c≤2*p := by unfold p; omega
  have hr : expected a b c≤p := by
    apply (ceilDiv_le_iff_le_mul hD).2
    calc
      a*b*c = b*(a*c) := by ring
      _ ≤ b*(2*p) := Nat.mul_le_mul_left _ ht
      _ = (2*b)*p := by ring
      _ ≤ (a+b+c-2)*p := Nat.mul_le_mul_right _ (by omega)
  have hB : 2*p≤a*c+1 := by dsimp [p]; omega
  have hx : (2*t)*c≤a*c+1 := calc
    (2*t)*c = 2*(c*t) := by ring
    _ ≤ 2*p := Nat.mul_le_mul_left 2 (hslots.trans hr)
    _ ≤ a*c+1 := hB
  have h' : (2*t)*c<(a+1)*c := by rw [Nat.add_mul,Nat.one_mul]; omega
  have := Nat.lt_of_mul_lt_mul_right h'
  omega

/-- Every strict deficit that is an exact multiple of L has the
bounded-grid witness, with no further size, parity or divisor gate. -/
theorem grid_of_multiple_deficit {a b c t : ℕ} (hs : Strict a b c)
    (hE : deficit a b c=t*L a b) : GridSpan a b c (expected a b c) := by
  have hr := expected_pos_lt_product hs
  have ha := hs.first
  have hb := hs.ordered₁
  have hbc := hs.ordered₂
  have hL : 0<L a b := by unfold L; omega
  have H := ((critical_plateau (by omega) hr.1 hr.2.le
    (by omega : 0<L a b+c)).mp rfl).2
  change (deficit a b c)*c≤expected a b c*L a b at H
  rw [hE,show t*L a b*c=(c*t)*L a b by ring] at H
  have hslots := Nat.le_of_mul_le_mul_right H hL
  exact grid_of_equal_budget hs (third_owners_fit hs hslots) hE

/-- The checked gate recognizes all exact L-multiple formats, and may
recognize other formats after cyclic axis permutations. -/
theorem cover_of_multiple_deficit {a b c t : ℕ} (hs : Strict a b c)
    (hE : deficit a b c=t*L a b) : Covers a b c := by
  have hr := expected_pos_lt_product hs
  have ha := hs.first
  have hb := hs.ordered₁
  have hbc := hs.ordered₂
  have hL : 0<L a b := by unfold L; omega
  have H := ((critical_plateau (by omega) hr.1 hr.2.le
    (by omega : 0<L a b+c)).mp rfl).2
  change (deficit a b c)*c≤expected a b c*L a b at H
  rw [hE,show t*L a b*c=(c*t)*L a b by ring] at H
  have hslots := Nat.le_of_mul_le_mul_right H hL
  have h := third_owners_fit hs hslots
  exact Or.inl ((gate_iff_exists (by omega : 0<c)).2
    ⟨t,h,h.trans hb,hslots,by rw [← hE]; unfold deficit; omega⟩)

#print axioms grid_of_multiple_deficit
#print axioms cover_of_multiple_deficit
end RectangularH3.Boundary.Matching
