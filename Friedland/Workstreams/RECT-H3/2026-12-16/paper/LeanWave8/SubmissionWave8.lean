import SubmissionWave7
import Wave8Cases

namespace RectangularH3.SubmissionWave8

structure Residual (a b c : ℕ) : Prop extends toPrevious : SubmissionWave7.Residual a b c where
  notExtraFinite : ¬ ExtraFinite a b c
  notOddClosed : ¬ OddClosed a b c
  notUniformClosed : ¬ UniformClosed a b c

abbrev Remaining : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → GridSpan a b c (expected a b c)

theorem exact_iff_remaining (hF : SubmissionWave7.FiniteCertificate)
    (hS : SubmissionWave7.ShortCertificate) (hA : AddedCertificate)
    (hO : OddCertificate) (hU : UniformCertificate) :
    H3Exact ↔ Remaining := by
  constructor
  · exact fun h a b c hs _ => exact_iff_grid.mp h a b c hs
  · intro h
    apply (SubmissionWave7.exact_iff_remaining hF hS).mpr
    intro a b c hs hp
    by_cases h' : ExtraFinite a b c
    · exact hA a b c hs h'
    by_cases hodd : OddClosed a b c
    · exact hO a b c hs hodd
    by_cases hunif : UniformClosed a b c
    · exact hU a b c hs hunif
    · exact h a b c hs ⟨hp,h',hodd,hunif⟩

#print axioms exact_iff_remaining
end RectangularH3.SubmissionWave8
