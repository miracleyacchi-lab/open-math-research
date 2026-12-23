import WidthSixOneEven1716
namespace RectangularH3.Backwards107

/-- Entire true even tail of the short shift d=1. -/
def sixShortOneEvenTailHit1716 : ℕ → ℕ → ℕ → Prop :=
  fun a b c => a=6 ∧ 20≤b ∧ b%2=0 ∧ c=b+1

theorem valid_six_short_one_even_tail1716 :
    ∀ {a b c : ℕ}, Strict a b c → sixShortOneEvenTailHit1716 a b c →
      GridSpan a b c (expected a b c) := by
  rintro a b c _ ⟨rfl,hb,he,rfl⟩
  exact WidthStep.grid_six_short_one_even_tail1716 hb he

/-- Original early predicate with arbitrary retained Q. In particular any
earlier exclusions and actual rank-top condition are retained by Q.
No Cap of Q is added. -/
theorem early_leaf_without_six_short_one_even_tail_iff1716
    (Q : ℕ → ℕ → ℕ → Prop) :
    (∀ {a b c}, Strict a b c → Q a b c → c≤L a b+4 →
      GridSpan a b c (expected a b c)) ↔
    (∀ {a b c}, Strict a b c → Q a b c → c≤L a b+4 →
      ¬sixShortOneEvenTailHit1716 a b c →
      GridSpan a b c (expected a b c)) := by
  constructor
  · intro h a b c hs hq hc _
    exact h hs hq hc
  · intro h a b c hs hq hc
    by_cases he : sixShortOneEvenTailHit1716 a b c
    · exact valid_six_short_one_even_tail1716 hs he
    · exact h hs hq hc he

#print axioms valid_six_short_one_even_tail1716
#print axioms early_leaf_without_six_short_one_even_tail_iff1716
end RectangularH3.Backwards107
