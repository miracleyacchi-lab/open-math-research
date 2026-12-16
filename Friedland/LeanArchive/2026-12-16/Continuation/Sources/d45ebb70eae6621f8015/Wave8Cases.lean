import Target
namespace RectangularH3.SubmissionWave8
def ExtraFinite (a b c : ℕ) : Prop := a=9 ∧ b=9 ∧ 28≤c ∧ c≤35

def OddClosed (a b c : ℕ) : Prop :=
  5≤a ∧ deficit a b c=L a b+2 ∧ Odd (a+b)

def UniformClosed (a b c : ℕ) : Prop :=
  ∃ m k e : ℕ, expected a b c=a*m ∧ b=m+k ∧ c=m+m+e ∧
    0<k ∧ k≤m ∧ 0<e ∧ e≤m

abbrev AddedCertificate : Prop :=
  ∀ a b c, Strict a b c → ExtraFinite a b c → GridSpan a b c (expected a b c)
abbrev OddCertificate : Prop :=
  ∀ a b c, Strict a b c → OddClosed a b c → GridSpan a b c (expected a b c)
abbrev UniformCertificate : Prop :=
  ∀ a b c, Strict a b c → UniformClosed a b c → GridSpan a b c (expected a b c)
end RectangularH3.SubmissionWave8
