import FBPostDPOldScopeProjection2039

/-! SOURCE-ONLY exact Checked-chain positive former-hit projections.
    No decoding of unresolved existential bank masks; caller must give
    an actual original predicate hit. All current literal guards retained. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

def FormerCheckedHit2039 (x : RankRow2039) : Prop :=
  let a:=x.a
  let b:=x.b
  let c:=smallRankHigh0225 x.a x.b x.r
  Checked42.sharedPay a b c ∨ Checked47.paid a b c ∨
  Checked48.physical a b c ∨ Checked49.paid a b c ∨
  Checked51.paid a b c ∨ Checked52.paid a b c ∨ Checked59Root.paid a b c

theorem originalBatchA_no_checkedHit2039 {x : RankRow2039}
    (g : Batch64.boxA x.a x.b x.r) : ¬FormerCheckedHit2039 x := by
  have p59 : Checked59Root.sub Checked60.A x.a x.b x.r := g.1
  have p60 : Checked60.A x.a x.b x.r := p59.1
  have p52 : Checked52.A x.a x.b x.r := p60.1.1.1.1
  have p51 : Checked51.A x.a x.b x.r := p52.1.1
  have p49 : Checked49.A x.a x.b x.r := p51.1.1
  have p48 : Checked48.A x.a x.b x.r := p49.1.1
  have p47 : Checked47.A x.a x.b x.r := p48.1.1
  intro hit
  unfold FormerCheckedHit2039 at hit
  dsimp only at hit
  rcases hit with h42|h47|h48|h49|h51|h52|h59
  · exact p47.1.2 h42
  · exact p47.2.2 h47
  · exact p48.1.2 h48
  · exact p49.1.2 h49
  · exact p51.1.2 h51
  · exact p52.1.2 h52
  · exact p59.2 h59

theorem originalBatchB_no_checkedHit2039 {x : RankRow2039}
    (g : Batch64.boxB x.a x.b x.r) : ¬FormerCheckedHit2039 x := by
  have p59 : Checked59Root.sub Checked60.B x.a x.b x.r := g
  have p60 : Checked60.B x.a x.b x.r := p59.1
  have p52 : Checked52.B x.a x.b x.r := p60.1.1
  have p51 : Checked51.B x.a x.b x.r := p52.1.1
  have p49 : Checked49.B x.a x.b x.r := p51.1.1
  have p48 : Checked48.B x.a x.b x.r := p49.1.1
  have p47 : Checked47.B x.a x.b x.r := p48.1.1
  intro hit
  unfold FormerCheckedHit2039 at hit
  dsimp only at hit
  rcases hit with h42|h47|h48|h49|h51|h52|h59
  · exact p47.1.2 h42
  · exact p47.2.2 h47
  · exact p48.1.2 h48
  · exact p49.1.2 h49
  · exact p51.1.2 h51
  · exact p52.1.2 h52
  · exact p59.2 h59

theorem postFA_checkedHit_excludes2039 {x : RankRow2039}
    (h : FormerCheckedHit2039 x) : ¬ExactRowGuard2039 PostDPFA2039 x := by
  intro g
  exact originalBatchA_no_checkedHit2039 (postFA_originalGuards2039 g).1 h

theorem postFB_checkedHit_excludes2039 {x : RankRow2039}
    (h : FormerCheckedHit2039 x) : ¬ExactRowGuard2039 PostDPFB2039 x := by
  intro g
  exact originalBatchB_no_checkedHit2039 (postFB_originalGuards2039 g).1 h

#print axioms originalBatchA_no_checkedHit2039
#print axioms originalBatchB_no_checkedHit2039
#print axioms postFA_checkedHit_excludes2039
#print axioms postFB_checkedHit_excludes2039
end RectangularH3.DotFiniteNarrow2039
