import Wave11Reduce
import ShortSeedDispatch

namespace RectangularH3.SubmissionWave11

/-- Short-axis certificates are required only for true first-width seeds
above the already checked first axes. Near and long cases retain the
literal residual GridSpan goal. -/
structure FocusedRoutes (n : ℕ) : Prop where
  short : SubmissionWave10.ShortSeedsAbove n
  near : ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    GridSpan a b c (expected a b c)
  long : ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    GridSpan a b c (expected a b c)

theorem exact_iff_focused {n : ℕ} (hn : 5≤n)
    (hF : SubmissionWave7.FiniteCertificate)
    (hS : SubmissionWave7.ShortCertificate) (hA : SubmissionWave8.AddedCertificate)
    (hO : SubmissionWave8.OddCertificate) (hU : SubmissionWave8.UniformCertificate)
    (hL : SubmissionWave9.Cert SubmissionWave9.DivisibleLong)
    (h9 : SubmissionWave9.Cert (fun a b _ => SubmissionWave9.SquareNine a b))
    (h4 : SubmissionWave9.Cert SubmissionWave9.FourSecondCovered)
    (hLow : ∀ a b c, a≤n → Strict a b c → c≤L a b → GridSpan a b c (expected a b c))
    (hSecond : SecondLayer) : H3Exact ↔ FocusedRoutes n := by
  constructor
  · intro h
    have H := exact_iff_grid.mp h
    refine ⟨?_,fun a b c hs _ _ _ => H a b c hs,fun a b c hs _ _ => H a b c hs⟩
    intro a u _ ha hu hg e t he _ hsl
    dsimp only
    intro _
    let j := ShortPlateau.firstTick (a*ShortPlateau.D a u*ShortPlateau.J a u)
      (2*e+ShortPlateau.J a u) (ShortPlateau.slope a e u t).toNat
    have hb : a≤e+2*j := by omega
    exact G59.complex_of_grid (H a (e+2*j) (e+2*j+u)
      (ShortPlateau.short_strict_of_gap ha hb hu hg))
  · intro h
    apply (exact_iff_remaining hF hS hA hO hU hL h9 h4
      (fun a b c ha hs hc => hLow a b c (ha.trans hn) hs hc) hSecond).mpr
    intro a b c hs hp
    by_cases hc : c≤L a b
    · exact SubmissionWave10.short_of_low_and_seeds hLow h.short a b c hs hc
    · by_cases he : c≤L a b+4
      · exact h.near a b c hs hp (by omega) he
      · exact h.long a b c hs hp (by omega)

#print axioms exact_iff_focused
end RectangularH3.SubmissionWave11
