import ShortDirectSeeds

namespace RectangularH3.SubmissionWave10

/-- First occurrence of a critical integer rank on each fixed-gap parity
line. Supplying these actual tangent witnesses, not just arithmetic
admissibility, discharges the whole short axis. -/
abbrev ShortSeeds : Prop :=
  ∀ a u, 4≤a → 0<u → u+2<a →
    ∀ e t, (e=a ∨ e=a+1) → t≤expected a e (e+u) →
      0 < ShortPlateau.slope a e u t →
      let j := ShortPlateau.firstTick (a*ShortPlateau.D a u*ShortPlateau.J a u)
        (2*e+ShortPlateau.J a u) (ShortPlateau.slope a e u t).toNat
      expected a (e+2*j) (e+2*j+u)=t+a*j → ComplexSpan a (e+2*j) (e+2*j+u)
        (expected a (e+2*j) (e+2*j+u))

abbrev ShortFromSeeds : Prop :=
  ShortSeeds → ∀ a b c, Strict a b c → c≤L a b →
    GridSpan a b c (expected a b c)

end RectangularH3.SubmissionWave10
