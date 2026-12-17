import ThirdGapGridOfRemaining104
import ThirdCanonicalMatching104
import EightAllGapThree104
import ThirdFiniteCritical102

namespace RectangularH3.EarlyTransport46
open scoped Nat

/-- Small-axis cases not covered by the uniform four-owner gate, axis eight,
and already checked low-width points on axes six and seven. -/
def ThirdSmallResidual105 (a b : Nat) : Prop :=
  a=4 ∨ (a=5 ∧ ((b%2=0 ∧ b<20) ∨ (b%2=1 ∧ b<65))) ∨
  (a=6 ∧ 19≤b ∧ b<45) ∨
  (a=7 ∧ 20≤b ∧ ((b%2=0 ∧ b<132) ∨ (b%2=1 ∧ b<41)))

def ThirdFourFixture105 (a b : Nat) : Prop :=
  (a=10 ∧ b=10) ∨ (a=11 ∧ b=16) ∨
  (a=12 ∧ b=12) ∨ (a=12 ∧ b=14)

theorem third_gap_grid_reduced105 {a b : Nat} (ha : 4≤a) (hab : a≤b)
    (small : (¬a ∣ expected a b (a+b+1)) → ThirdSmallResidual105 a b →
      GridSpan a b (a+b+1) (expected a b (a+b+1)))
    (canonical : (¬a ∣ expected a b (a+b+1)) → ∀ s, s<a →
      s*(a+b-2-s+1)≤a*b-expected a b (a+b+1) →
      a*b-expected a b (a+b+1)<(s+1)*(a+b-2-s) →
      a*b-expected a b (a+b+1)≤s*(a+b-2) →
      expected a b (a+b+1)<(a+b+1)*s →
      GridSpan a b (a+b+1) (expected a b (a+b+1)))
    (finite : (¬a ∣ expected a b (a+b+1)) → ¬ThirdFourFixture105 a b →
      (5≤a → 17≤b → expected a b (a+b+1)≠(a*(2*b+3)) ⌈/⌉ 4) →
      ((9≤a ∧ a<25 ∧ 2*b≤(3*a-1)*(2*a-1)) ∨
      (25≤a ∧ a<116 ∧ b<696)) → GridSpan a b (a+b+1) (expected a b (a+b+1))) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  by_cases hf : 5≤a ∧ 17≤b ∧ expected a b (a+b+1)=(a*(2*b+3)) ⌈/⌉ 4
  · exact third_gap_direct_four_unified103 hf.1 hf.2.1 hf.2.2
  by_cases hfix : ThirdFourFixture105 a b
  · exact third_four_fixtures_critical102 hfix
  apply third_gap_grid_of_remaining104 ha hab
  · intro hd hs
    have hs' : a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
    rcases hs' with rfl | rfl | rfl | rfl | rfl
    · exact small hd (Or.inl rfl)
    · have hg : ¬((b%2=0 ∧ 20≤b) ∨ (b%2=1 ∧ 65≤b)) := by
        intro h
        have hw : 17≤b := by rcases h with h|h <;> omega
        exact hf ⟨by decide,hw,(third_five_direct_iff104 b).2 h⟩
      apply small hd
      exact Or.inr (Or.inl ⟨rfl, by
        by_cases h : b%2=0
        · exact Or.inl ⟨h, by omega⟩
        · exact Or.inr ⟨by omega,by omega⟩⟩)
    · by_cases hl : b≤18
      · exact third_gap_low_widths_6_104 b hab hl
      · have hu : b<45 := by
          by_contra! h
          exact hf ⟨by decide,by omega,(third_six_direct_iff104 b).2 h⟩
        exact small hd (Or.inr (Or.inr (Or.inl ⟨rfl,by omega,hu⟩)))
    · by_cases hl : b≤19
      · exact third_gap_low_widths_7_104 b hab hl
      · have hg : ¬((b%2=0 ∧ 132≤b) ∨ (b%2=1 ∧ 41≤b)) := by
          intro h
          exact hf ⟨by decide,by omega,(third_seven_direct_iff104 b).2 h⟩
        apply small hd
        exact Or.inr (Or.inr (Or.inr ⟨rfl,by omega,by
          by_cases h : b%2=0
          · exact Or.inl ⟨h,by omega⟩
          · exact Or.inr ⟨by omega,by omega⟩⟩))
    · exact third_gap_eight_all104 hab
  · intro hd s hs hlo hhi hE
    by_cases hslots : (a+b+1)*s≤expected a b (a+b+1)
    · exact third_gap_actual_canonical_nonnegative104 ha hab hs hlo hslots hE
    · exact canonical hd s hs hlo hhi hE (by omega)
  · exact fun hd => finite hd hfix (fun h₁ h₂ h₃ => hf ⟨h₁,h₂,h₃⟩)

#print axioms third_gap_grid_reduced105
end RectangularH3.EarlyTransport46

