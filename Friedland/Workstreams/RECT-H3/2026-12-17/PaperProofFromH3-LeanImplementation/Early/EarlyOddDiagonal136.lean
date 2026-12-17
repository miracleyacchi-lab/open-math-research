import EarlyScope127
import FastBinaryTangent
import OddData5_5_8
import OddData7_7_12

/-! The two actual exceptions in the odd-by-odd BOUNDARY construction. -/
namespace RectangularH3.Backwards107

theorem grid_oddDiagonal_5_5_8_136 : Goal 5 5 8 :=
  FastBinary.binary_grid (by decide) FastBinary.OddData5_5_8_verified

theorem grid_oddDiagonal_7_7_12_136 : Goal 7 7 12 :=
  FastBinary.binary_grid (by decide) FastBinary.OddData7_7_12_verified

/-- The remaining odd diagonal geometry, with exactly the two paper
exceptions removed. The full tangent is still required in the conclusion. -/
def OddDiagonalRemainder136 (P : Scope) : Prop :=
  ∀ {a b}, Need P a b (L a b) → Odd a → Odd b →
    (a,b) ≠ (5,5) → (a,b) ≠ (7,7) → Goal a b (L a b)

theorem diagonal_of_odd_remainder136 {P : Scope}
    (hrest : OddDiagonalRemainder136 P) {a b c : ℕ}
    (h : Need P a b c) (hc : c=L a b) : Goal a b c := by
  subst c
  by_cases he : Even a ∨ Even b
  · exact even_diagonal_grid127 h.strict.first (h.strict.first.trans h.strict.ordered₁) he
  by_cases h5 : (a,b)=(5,5)
  · injection h5 with ha hb
    subst a
    subst b
    exact grid_oddDiagonal_5_5_8_136
  by_cases h7 : (a,b)=(7,7)
  · injection h7 with ha hb
    subst a
    subst b
    exact grid_oddDiagonal_7_7_12_136
  exact hrest h (Nat.not_even_iff_odd.mp (fun h => he (.inl h)))
    (Nat.not_even_iff_odd.mp (fun h => he (.inr h))) h5 h7

/-- The early field can consume the paper's actual off-diagonal branches
and only the nonexceptional odd-by-odd geometric theorem. -/
theorem early_of_off_diagonal_and_odd136 {P : Scope}
    (hoff : ∀ {a b c}, Need P a b c → c ≤ L a b+4 → c ≠ L a b → Goal a b c)
    (hodd : OddDiagonalRemainder136 P) :
    ∀ {a b c}, Need P a b c → c ≤ L a b+4 → Goal a b c := by
  intro a b c h hc
  by_cases hd : c=L a b
  · exact diagonal_of_odd_remainder136 hodd h hd
  · exact hoff h hc hd

#print axioms grid_oddDiagonal_5_5_8_136
#print axioms grid_oddDiagonal_7_7_12_136
#print axioms diagonal_of_odd_remainder136
#print axioms early_of_off_diagonal_and_odd136
end RectangularH3.Backwards107
