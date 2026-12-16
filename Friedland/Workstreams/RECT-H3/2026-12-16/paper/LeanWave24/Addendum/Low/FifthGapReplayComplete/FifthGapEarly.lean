import TopTail
import OneTailExact

namespace RectangularH3.OneSided.Many.Fifth

/-- The top residue is handled at every quotient from three onwards.
The one lower admissible quotient is recorded separately as open. -/
theorem fifth_gap_six (b : ℕ) (hb : 27≤b) (h : b%7=6) :
    GridSpan 4 b (b+7) (expected 4 b (b+7)) := by
  change GridSpan 4 b (b+5+2) (expected 4 b (b+5+2))
  apply TailPlus.Top.top_residue b 5 (by decide) h
  · right
    omega
  · omega

/-- Three unrestricted congruence classes above the exact rank threshold. -/
theorem fifth_gap_early (b : ℕ) (hb : 19≤b)
    (h : b%7=0 ∨ b%7=1 ∨ b%7=2 ∨ (b%7=6 ∧ b≠20)) :
    GridSpan 4 b (b+7) (expected 4 b (b+7)) := by
  change GridSpan 4 b (b+5+2) (expected 4 b (b+5+2))
  rcases h with h | h | h | ⟨h,hne⟩
  · exact Many.long_gap b 5 (by omega) (by decide) (by omega) (by omega)
  · exact Unary.long_gap_offset_one b 5 (by omega) (by decide) (by omega) (by omega)
  · exact Offset.long_gap_offset_two b 5 (by omega) (by decide) (by omega) (by omega)
  · exact fifth_gap_six b (by omega) h

def CoversEarly (a b c : ℕ) : Prop :=
  a=4 ∧ c=b+7 ∧ 19≤b ∧
    (b%7=0 ∨ b%7=1 ∨ b%7=2 ∨ (b%7=6 ∧ b≠20))

theorem early_grid {a b c : ℕ} (h : CoversEarly a b c) : GridSpan a b c (expected a b c) := by
  rcases h with ⟨rfl,rfl,hb,hr⟩
  exact fifth_gap_early b hb hr

#print axioms fifth_gap_six
#print axioms fifth_gap_early
#print axioms early_grid
end RectangularH3.OneSided.Many.Fifth
