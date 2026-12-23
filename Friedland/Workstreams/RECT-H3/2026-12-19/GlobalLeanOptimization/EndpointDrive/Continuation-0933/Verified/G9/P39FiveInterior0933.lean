import Five812CutP380853
import P36SmallDeficitInterior0812
import P36ExtraAncestorNegatives0812
import SmallDeficitParabolicRemainderHit0812

namespace RectangularH3.Backwards107

/-- Every strict a=5 true endpoint lies in the old small-deficit domain,
so its already accepted literal two-band and both Spare residue tests
apply without an extra small-deficit or gap hypothesis. -/
theorem five_p39_interior0933 {b c : ℕ}
    (hs : Strict 5 b c)
    (ht : c=smallRankHigh0225 5 b (expected 5 b c))
    (hp : scopeAfterFive8120853 5 b c) :
    DirectSmallDeficitInterior0812 5 b c := by
  have hb := hs.ordered₁
  have hc := hs.ordered₂
  have hu := hs.upper
  have hs0 : Strict 5 b (b+1) := ⟨hs.first,hb,by omega,by omega⟩
  have hd0 : deficit 5 b (b+1)≤3*b :=
    (small_deficit_at_first_c_iff0258 (a:=5) (b:=b) (by decide) hb).mpr (by decide)
  have hd := small_deficit_monotone_on_strict0143 hs0 hs (by omega) hd0
  exact p36_small_deficit_interior0812 hs hp.1.1.1 ht hd

/-- The accepted old first-band Remainder hit gives this quadratic width
bound on every P39 surviving a=5 first-band excess s≥3. This restricts
unbounded widths also at gaps ≥6 without a new geometric witness. -/
theorem five_p39_first_band_width0933 {b c s : ℕ}
    (hs : Strict 5 b c)
    (ht : c=smallRankHigh0225 5 b (expected 5 b c))
    (hp : scopeAfterFive8120853 5 b c)
    (he : deficit 5 b c=L 5 b+s) (hs3 : 3≤s) :
    b+3+s≤5*s*(s+3) := by
  have htop := (five_p39_interior0933 hs ht hp).2.2.1
  have hno := p36_no_remainderActualHit2258_0812 hp.1.1.1
  have h := first_band_residual_width_bound0812 hs he hs3 htop hno
  have hL : L 5 b=b+3 := by unfold L; omega
  rw [hL] at h
  exact h

#print axioms five_p39_interior0933
#print axioms five_p39_first_band_width0933
end RectangularH3.Backwards107
