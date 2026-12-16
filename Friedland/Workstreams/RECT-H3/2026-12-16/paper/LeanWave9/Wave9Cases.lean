import Target
namespace RectangularH3.SubmissionWave9

def DivisibleLong (a b c : ℕ) : Prop :=
  L a b ≤ c ∧ (a ∣ expected a b c ∨ b ∣ expected a b c)

def SquareNine (a b : ℕ) : Prop := a = 9 ∧ b = 9

def FourSecondCovered (a b c : ℕ) : Prop :=
  a = 4 ∧ deficit a b c = L a b + 2 ∧
    ¬ ((b,c)=(11,25) ∨ (b,c)=(25,66) ∨ (b,c)=(27,72))

abbrev Cert (P : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ a b c, Strict a b c → P a b c → GridSpan a b c (expected a b c)

end RectangularH3.SubmissionWave9
