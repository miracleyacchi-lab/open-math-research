import EasySeedPropagation

namespace RectangularH3.SubmissionWave7

def NewFinite (a b c : ℕ) : Prop :=
  b=9 ∧ (a=7 ∨ (a=8 ∧ 10≤c ∧ c≤55) ∨ (a=9 ∧ 10≤c ∧ c≤27))

def NewShort (a b c : ℕ) : Prop :=
  c=b+3 ∧ ((a=7 ∧ b%2=1) ∨ (a=8 ∧ ShortPlateau.EasyWidth a b 3 (expected a b c)))

abbrev FiniteCertificate :=
  ∀ a b c, Strict a b c → NewFinite a b c → GridSpan a b c (expected a b c)

abbrev ShortCertificate :=
  ∀ a b c, Strict a b c → NewShort a b c → GridSpan a b c (expected a b c)

end RectangularH3.SubmissionWave7
