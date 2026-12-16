import WideLowFinish35
import WideRampFinal35

/-! The reduced critical third-axis denominator is the sole gate.
There are no aspect-ratio, first-axis, rounding or efficiency gates. -/
namespace RectangularH3.Wide29
variable {a b c p q : ℕ}

theorem low_ratio_bound (H : Strict a b c) (hq : 0<q)
    (he : q*expected a b c=p*c) : q<p ∧ 2*p<q*a := by
  obtain ⟨hl,hu⟩ := first_ratio_bounds H
  have hx := Nat.mul_lt_mul_of_pos_left hl hq
  rw [he] at hx
  have hy := Nat.mul_lt_mul_of_pos_left hu hq
  rw [Nat.mul_left_comm q 2,he,←Nat.mul_assoc,←Nat.mul_assoc] at hy
  exact ⟨Nat.lt_of_mul_lt_mul_right hx,Nat.lt_of_mul_lt_mul_right hy⟩

theorem every_third (H : Strict a b c) (hd : c∣3*expected a b c) :
    GridSpan a b c (expected a b c) := by
  by_cases ha : 13≤a
  · exact all_thirds H ha hd
  obtain ⟨p,he⟩ := hd
  rw [Nat.mul_comm c p] at he
  by_cases hm : p%3=0
  · obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hm
    apply integral_third H
    refine ⟨k,Nat.eq_of_mul_eq_mul_left (show 0<3 by decide) ?_⟩
    rw [he,hk];ring
  have hz : p*c%3=0 := by rw [←he,Nat.mul_mod_right]
  rw [Nat.mul_mod] at hz
  have hc : 3∣c := by
    apply Nat.dvd_of_mod_eq_zero
    rcases (show p%3=1 ∨ p%3=2 by omega) with r|r <;> rw [r] at hz <;> omega
  obtain ⟨hp,hl⟩ := low_ratio_bound H (by decide) he
  exact Low35.low_grid H (.inl rfl) hp hl hc he
    (Low35.entry3 H.first (by omega) hp hl hm)

theorem every_quarter (H : Strict a b c) (hd : c∣4*expected a b c) :
    GridSpan a b c (expected a b c) := by
  by_cases ha : 13≤a
  · exact all_quarters H ha hd
  obtain ⟨p,he⟩ := hd
  rw [Nat.mul_comm c p] at he
  by_cases hm : p%2=0
  · obtain ⟨u,hu⟩ := Nat.dvd_of_mod_eq_zero hm
    apply half_third H
    refine ⟨u,Nat.eq_of_mul_eq_mul_left (show 0<2 by decide) ?_⟩
    rw [hu] at he
    rw [←Nat.mul_assoc,show 2*2=4 by decide,he]
    ring
  have hz : p*c%4=0 := by rw [←he,Nat.mul_mod_right]
  rw [Nat.mul_mod] at hz
  have hc : 4∣c := by
    apply Nat.dvd_of_mod_eq_zero
    rcases (show p%4=1 ∨ p%4=3 by omega) with r|r <;> rw [r] at hz <;> omega
  obtain ⟨hp,hl⟩ := low_ratio_bound H (by decide) he
  exact Low35.low_grid H (.inr rfl) hp hl hc he
    (Low35.entry4 H.first (by omega) hp hl hm)

/-- The two disjuncts capture exactly the reduced denominators
1,2,3,4 of R/c. Complex witnesses are converted to the genuine
fixed integer grid in each branch. -/
theorem every_through_four (H : Strict a b c)
    (hd : c∣3*expected a b c ∨ c∣4*expected a b c) :
    GridSpan a b c (expected a b c) := by
  rcases hd with h|h
  · exact every_third H h
  exact every_quarter H h

theorem denominator_le_four (H : Strict a b c) (hq : 1≤q) (hu : q≤4)
    (hd : c∣q*expected a b c) : GridSpan a b c (expected a b c) := by
  rcases (show q=1 ∨ q=2 ∨ q=3 ∨ q=4 by omega) with rfl|rfl|rfl|rfl
  · rw [Nat.one_mul] at hd
    exact integral_third H hd
  · exact half_third H hd
  · exact every_third H hd
  exact every_quarter H hd

#print axioms every_third
#print axioms every_quarter
#print axioms every_through_four
#print axioms denominator_le_four
end RectangularH3.Wide29
