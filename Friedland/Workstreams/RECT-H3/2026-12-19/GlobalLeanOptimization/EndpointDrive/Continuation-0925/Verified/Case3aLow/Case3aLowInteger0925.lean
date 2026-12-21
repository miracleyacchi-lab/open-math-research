import AxisGraphRemainder

namespace RectangularH3.Backwards107

/-- Low Case 3a, exactly the archived actual ordinary chart's integral-capacity gate. -/
def sharedSpineCase3aLowIntegerHit0925 (a b c : ℕ) : Prop :=
  13 ≤ a ∧ L a b+3 ≤ deficit a b c ∧ deficit a b c ≤ L a b+9 ∧
  2*deficit a b c ≤ 3*b ∧
  (expected a b c-c)*(L a b%(deficit a b c-L a b)) ≤
    expected a b c*L a b-deficit a b c*c

theorem case3a_low_integer_grid_0925 {a b c : ℕ}
    (hs : Strict a b c) (h : sharedSpineCase3aLowIntegerHit0925 a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with ⟨ha, hlo, hhi, _, hslack⟩
  let d := deficit a b c-L a b
  have hf : deficit a b c = L a b+d := by dsimp [d]; omega
  have hD : 3 ≤ d := by omega
  have hw : 2*d ≤ L a b := by
    have hb := hs.ordered₁
    unfold L at *
    omega
  exact AxisGraph.strict_remainder hs hD hf hw hslack

theorem case3a_low_divisible_grid_0925 {a b c d : ℕ}
    (hs : Strict a b c) (ha : 13 ≤ a) (h3 : 3 ≤ d) (h9 : d ≤ 9)
    (hf : deficit a b c=L a b+d) (hdiv : d ∣ L a b) :
    GridSpan a b c (expected a b c) := by
  apply AxisGraph.strict_dvd hs h3 hf _ hdiv
  have hb := hs.ordered₁
  unfold L
  omega

theorem case3a_low_integer_13_38_383_0925 :
    GridSpan 13 38 383 438 := by
  have hs : Strict 13 38 383 := ⟨by decide,by decide,by decide,by decide⟩
  have h : sharedSpineCase3aLowIntegerHit0925 13 38 383 := by
    unfold sharedSpineCase3aLowIntegerHit0925
    decide +kernel
  have hr : expected 13 38 383 = 438 := by decide +kernel
  simpa only [hr] using case3a_low_integer_grid_0925 hs h

#print axioms case3a_low_integer_grid_0925
#print axioms case3a_low_divisible_grid_0925
#print axioms case3a_low_integer_13_38_383_0925

end RectangularH3.Backwards107
