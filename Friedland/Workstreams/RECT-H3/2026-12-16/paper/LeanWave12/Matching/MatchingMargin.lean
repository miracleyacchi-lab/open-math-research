import MatchingMultiples

namespace RectangularH3.Boundary.Matching

/-- A strict one-unit margin in the critical arithmetic is enough to
round UP the number of marks per slice. -/
theorem slots_of_margin {a b c t : ℕ} (hs : Strict a b c)
    (hE : deficit a b c≤t*L a b)
    (hm : (t*L a b-deficit a b c)*c<L a b) :
    c*t≤expected a b c := by
  let r := expected a b c
  let E := deficit a b c
  let d := t*L a b-E
  have ha := hs.first
  have hb := hs.ordered₁
  have hbc := hs.ordered₂
  have hr := expected_pos_lt_product hs
  have hL : 0<L a b := by unfold L; omega
  have H : E*c≤r*L a b := ((critical_plateau (by omega) hr.1 hr.2.le
    (by omega : 0<L a b+c)).mp rfl).2
  have he : E+d=t*L a b := by dsimp [d,E]; omega
  have hh : (c*t)*L a b=E*c+d*c := calc
    _ = (t*L a b)*c := by ring
    _ = _ := by rw [← he,Nat.add_mul]
  change d*c<L a b at hm
  change c*t≤r
  by_contra! hn
  have H' := Nat.mul_le_mul_right (L a b) (show r+1≤c*t by omega)
  rw [Nat.add_mul,Nat.one_mul,hh] at H'
  omega

theorem grid_of_rounding_margin {a b c t : ℕ} (hs : Strict a b c)
    (hE : deficit a b c≤t*L a b)
    (hm : (t*L a b-deficit a b c)*c<L a b) :
    GridSpan a b c (expected a b c) := by
  have hslots := slots_of_margin hs hE hm
  have hfit := third_owners_fit hs hslots
  have ha := hs.first
  have hb := hs.ordered₁
  have hc := hs.ordered₂
  exact grid_of_matching_budget hfit (hfit.trans hb) (by omega) (by omega) hslots
    (by unfold deficit at hE; omega)

theorem short_one_below_multiple {a b c t : ℕ} (hs : Strict a b c)
    (hc : c<L a b) (hE : deficit a b c+1=t*L a b) :
    GridSpan a b c (expected a b c) := by
  apply grid_of_rounding_margin (t:=t) hs (by omega)
  rw [← hE,show deficit a b c+1-deficit a b c=1 by omega,Nat.one_mul]
  exact hc

#print axioms grid_of_rounding_margin
#print axioms short_one_below_multiple
end RectangularH3.Boundary.Matching
