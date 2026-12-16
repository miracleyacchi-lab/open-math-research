import Wave14ExactResidual
import Wave14ShortKeys

namespace RectangularH3.SubmissionWave14

/-- Each higher first axis needs only finitely many short-axis checks, indexed
by the gap, the parity starting width, and an initial rank value. -/
structure OutstandingBySeeds : Prop where
  short39 : ShortSeed39
  short70 : ShortSeed70
  shortAbove : SubmissionWave10.ShortSeedsAbove 7
  near : ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    GridSpan a b c (expected a b c)
  long : ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    GridSpan a b c (expected a b c)

theorem exact_iff_by_seeds : H3Exact ↔ OutstandingBySeeds := by
  constructor
  · intro h
    have H := exact_iff_grid.mp h
    have hO := exact_iff_outstanding.mp h
    refine ⟨hO.short39,hO.short70,?_,hO.near,hO.long⟩
    intro a u _ ha hu hg e t he _ hs
    dsimp only
    intro _
    let j := ShortPlateau.firstTick (a*ShortPlateau.D a u*ShortPlateau.J a u)
      (2*e+ShortPlateau.J a u) (ShortPlateau.slope a e u t).toNat
    have hb : a≤e+2*j := by omega
    exact G59.complex_of_grid (H a (e+2*j) (e+2*j+u)
      (ShortPlateau.short_strict_of_gap ha hb hu hg))
  · intro h
    apply exact_iff_outstanding.mpr
    refine ⟨h.short39,h.short70,?_,h.near,h.long⟩
    intro a b c hs _ hc _
    exact SubmissionWave10.short_of_low_and_seeds
      (fun _ _ _ ha hs hc =>
        G59.short_first_le_seven_after_matching G59.seven_matching_route h.short39 h.short70 hs ha hc)
      h.shortAbove a b c hs hc

#print axioms exact_iff_by_seeds
end RectangularH3.SubmissionWave14
