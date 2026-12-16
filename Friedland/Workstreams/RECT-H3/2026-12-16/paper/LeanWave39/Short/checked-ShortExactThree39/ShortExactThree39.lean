import ShortAxisPair39
import ShortTwelveAllBut39

/-! A pointwise conclusion outside two individual triples, followed by
a two-way short-family equivalence. No finite width bound, no gap or
parity tail restriction, and no assumed grid at a different dimension. -/
namespace RectangularH3.SubmissionWave39

theorem ten_to_twelve_outside {a b c : ℕ} (ha : 10 ≤ a) (ha' : a ≤ 12)
    (hab : a ≤ b) (hbc : b < c) (hc : c ≤ a+b-2)
    (hp : (a,b,c) ≠ (12,120,124)) (hq : (a,b,c) ≠ (12,139,141)) :
    GridSpan a b c (expected a b c) := by
  by_cases h : a ≤ 11
  · exact ten_eleven_short ha h hab hbc hc
  have eq : a = 12 := by omega
  subst a
  have hs := ordered_short_strict (a:=12) (by decide) hab hbc hc
  exact twelve_short_all_but hs hc
    (fun he => hp (congrArg (Prod.mk 12) he))
    (fun he => hq (congrArg (Prod.mk 12) he))

theorem short_ten_to_twelve_iff :
    (∀ a b c : ℕ, 10 ≤ a → a ≤ 12 → a ≤ b → b < c → c ≤ a+b-2 →
      GridSpan a b c (expected a b c)) ↔
    GridSpan 12 120 124 703 ∧ GridSpan 12 139 141 811 := by
  constructor
  · intro h
    exact ⟨h 12 120 124 (by decide) (by decide) (by decide) (by decide) (by decide),
      h 12 139 141 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · rintro ⟨h₁,h₂⟩ a b c ha ha' hab hbc hc
    by_cases hp : (a,b,c) = (12,120,124)
    · obtain ⟨rfl,e⟩ := Prod.mk.inj hp
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact h₁
    by_cases hq : (a,b,c) = (12,139,141)
    · obtain ⟨rfl,e⟩ := Prod.mk.inj hq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact h₂
    exact ten_to_twelve_outside ha ha' hab hbc hc hp hq

#print axioms ten_to_twelve_outside
#print axioms short_ten_to_twelve_iff
end RectangularH3.SubmissionWave39
