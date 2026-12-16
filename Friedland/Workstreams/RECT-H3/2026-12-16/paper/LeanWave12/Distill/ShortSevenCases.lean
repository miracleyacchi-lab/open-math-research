import Target

namespace RectangularH3.SubmissionWave12

def ClosedShortSeven (a b c : ℕ) : Prop :=
  a≤7 ∧ c≤L a b ∧ (a=7 →
    ¬ ((39≤b ∧ b%2=1 ∧ c-b=1) ∨ (70≤b ∧ b%2=0 ∧ c-b=2)))

abbrev ShortSevenCertificate : Prop :=
  ∀ a b c, Strict a b c → ClosedShortSeven a b c →
    GridSpan a b c (expected a b c)

end RectangularH3.SubmissionWave12
