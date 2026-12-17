import ThirdGapRoute107
namespace RectangularH3.EarlyTransport46
open scoped Nat

/-- Keep the actual canonical gate on both callbacks. In particular the
bounded rectangle alone is not the negative-budget remainder. -/
def ThirdBase107 (a b s : Nat) : Prop :=
  9 ≤ a ∧ a ≤ b ∧ ¬a ∣ expected a b (a+b+1) ∧ ¬ThirdFourFixture105 a b ∧
  (17 ≤ b → expected a b (a+b+1) ≠ (a*(2*b+3)) ⌈/⌉ 4) ∧
  s < a ∧ s*(a+b-2-s+1) ≤ a*b-expected a b (a+b+1) ∧
  a*b-expected a b (a+b+1) < (s+1)*(a+b-2-s)

def ThirdThin107 (a b s : Nat) : Prop :=
  ThirdBase107 a b s ∧ 6 ≤ s ∧
  a*b-expected a b (a+b+1) ≤ s*(a+b-2) ∧
  expected a b (a+b+1) < (a+b+1)*s ∧
  2*s+1 ≤ a ∧ a+1 ≤ 4*s ∧ (a-2*s)*b+2 ≤ s*(2*a-1) ∧ b+2 ≤ 4*s*s+s

def ThirdNegative107 (a b s : Nat) : Prop :=
  ThirdBase107 a b s ∧ s*(a+b-2) < a*b-expected a b (a+b+1) ∧
  ((a<25 ∧ 2*b≤(3*a-1)*(2*a-1)) ∨ (25≤a ∧ a<116 ∧ b<696))

/-- Only the second callback has a finite scope. The positive thin case
need not be supplied there, even inside the finite rectangle. -/
theorem third_gap_disjoint107 {a b : Nat} (ha : 4≤a) (hab : a≤b)
    (thin : ∀ s, ThirdThin107 a b s →
      GridSpan a b (a+b+1) (expected a b (a+b+1)))
    (neg : ∀ s, ThirdNegative107 a b s →
      GridSpan a b (a+b+1) (expected a b (a+b+1))) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  by_cases hsmall : a≤8
  · exact third_gap_four_to_eight107 ha hsmall hab
  have h9 : 9≤a := by omega
  by_cases hd : a ∣ expected a b (a+b+1)
  · exact third_gap_divisible_grid104 ha hab hd
  by_cases hfix : ThirdFourFixture105 a b
  · exact third_four_fixtures_critical102 hfix
  by_cases hd4 : 17 ≤ b ∧ expected a b (a+b+1) = (a*(2*b+3)) ⌈/⌉ 4
  · exact third_gap_direct_four_unified103 (by omega) hd4.1 hd4.2
  have hf : 17 ≤ b → expected a b (a+b+1) ≠ (a*(2*b+3)) ⌈/⌉ 4 :=
    fun h1 h2 => hd4 ⟨h1,h2⟩
  obtain ⟨s,hs,hlo,hhi⟩ := third_canonical_critical_band101 ha hab
  change s*(a+b-2-s+1) ≤ a*b-expected a b (a+b+1) at hlo
  change a*b-expected a b (a+b+1) < (s+1)*(a+b-2-s) at hhi
  have base : ThirdBase107 a b s := ⟨h9,hab,hd,hfix,hf,hs,hlo,hhi⟩
  by_cases hE : a*b-expected a b (a+b+1) ≤ s*(a+b-2)
  · by_cases slots : (a+b+1)*s ≤ expected a b (a+b+1)
    · exact third_gap_actual_canonical_nonnegative104 ha hab hs hlo slots hE
    by_cases low : s ≤ 4
    · exact third_gap_canonical_le_four_grid106 ha hab hs low hlo hE
    by_cases five : s = 5
    · subst s
      exact third_gap_canonical_five_grid106 ha hab hlo hE hs
    have short := Nat.lt_of_not_ge slots
    exact thin s ⟨base,by omega,hE,short,third_canonical_thin_bounds105 ha hab hs hlo short⟩
  have hn := Nat.lt_of_not_ge hE
  by_cases big : 116 ≤ a
  · obtain ⟨hw,hb⟩ := third_negative_critical_width101 big hab hn hhi
    exact third_gap_analytic_pure_grid100 (by omega) hw hb (hf (by omega))
  by_cases hm : 25≤a
  · by_cases hb : 696≤b
    · exact third_gap_analytic_pure_grid100 hm (by omega) hb (hf (by omega))
    exact neg s ⟨base,hn,Or.inr ⟨hm,by omega,by omega⟩⟩
  by_cases hw : (3*a-1)*(2*a-1)<2*b
  · have h := third_four_owner_width101 ha hw
    exact (hf h.1 h.2).elim
  exact neg s ⟨base,hn,Or.inl ⟨by omega,by omega⟩⟩

/-- A maskless row union is applied only to the genuine negative part.
Its freshness is independent of the chosen enumeration. -/
theorem third_gap_filtered107 {a b : Nat} (ha : 4≤a) (hab : a≤b)
    (Hit : Nat → Nat → Prop)
    (known : ∀ {i j : Nat}, Hit i j →
      GridSpan i j (i+j+1) (expected i j (i+j+1)))
    (thin : ∀ s, ThirdThin107 a b s →
      GridSpan a b (a+b+1) (expected a b (a+b+1)))
    (neg : ∀ s, ThirdNegative107 a b s → ¬Hit a b →
      GridSpan a b (a+b+1) (expected a b (a+b+1))) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  apply third_gap_disjoint107 ha hab thin
  intro s hn
  by_cases hit : Hit a b
  · exact known hit
  exact neg s hn hit

#print axioms third_gap_disjoint107
#print axioms third_gap_filtered107
end RectangularH3.EarlyTransport46
