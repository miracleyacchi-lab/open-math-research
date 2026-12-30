import FinitePostDPEnumeration2039

/-! SOURCE-ONLY exact old scope projections from the selected F core.
    Positive original hits are sufficient to reject a row; unknown or false
    evaluator results are NOT exclusions. No new physical theorem. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

/-- Q193 is the exact HardPhysicalRankKeyP71 W193 CurrentP71.hard. -/
theorem exactRow_hard2039 {B : Scope} {x : RankRow2039} (g : ExactRowGuard2039 B x) :
    CurrentP71.hard x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r :=
  g.2.2.1.2

theorem exactRow_W1932039 {B : Scope} {x : RankRow2039} (g : ExactRowGuard2039 B x) :
    W193 x.a x.b (smallRankHigh0225 x.a x.b x.r) :=
  g.2.2.1.1

theorem originalNotHard_excludes2039 {B : Scope} {x : RankRow2039}
    (hit : ¬CurrentP71.hard x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r) :
    ¬ExactRowGuard2039 B x := fun g=>hit (exactRow_hard2039 g)

/-- Unified93.boxes = Charge92.unmetBox (Charge90.unmetBox (Reduce66.unmetBox P)).
    All three original reject actual hits at cHigh AND the same rank r. -/
theorem boxes_originalGuards2039 {P : Scope} {a b r : Nat}
    (g : Unified93.boxes P a b r) :
    P a b r ∧
    ¬Flow66.passes a b (smallRankHigh0225 a b r) r ∧
    ¬Charge90.passes a b (smallRankHigh0225 a b r) r ∧
    ¬Charge92.accepts a b (smallRankHigh0225 a b r) r :=
  ⟨g.1.1.1,g.1.1.2,g.1.2,g.2⟩

/-- Preserve donor ancestry: original FA includes Donor108/D93 around the
    same trim boxes, so this explicitly unwraps them, not an ad hoc filter. -/
theorem postFA_originalGuards2039 {x : RankRow2039} (g : ExactRowGuard2039 PostDPFA2039 x) :
    Batch64.boxA x.a x.b x.r ∧
    ¬Flow66.passes x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r ∧
    ¬Charge90.passes x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r ∧
    ¬Charge92.accepts x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r ∧
    ¬Charge101.accepts x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r := by
  have base : beyond Unified109.finiteA x.a x.b x.r := g.1.1.1.1.1
  have u : Unified109.finiteA x.a x.b x.r := base.1.1.1
  have ch : Charge101.unmetBox Unified93.fa x.a x.b x.r := u.1
  have f : Unified93.fa x.a x.b x.r := ch.1
  have box : Unified93.boxes Batch64.boxA x.a x.b x.r := f.1
  obtain ⟨p,f66,ch90,ch92⟩ := boxes_originalGuards2039 box
  exact ⟨p,f66,ch90,ch92,ch.2⟩

theorem postFB_originalGuards2039 {x : RankRow2039} (g : ExactRowGuard2039 PostDPFB2039 x) :
    Batch64.boxB x.a x.b x.r ∧
    ¬Flow66.passes x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r ∧
    ¬Charge90.passes x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r ∧
    ¬Charge92.accepts x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r ∧
    ¬Charge101.accepts x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r := by
  have base : beyond (Charge101.unmetBox Unified93.fb) x.a x.b x.r := g.1.1.1.1.1
  have ch : Charge101.unmetBox Unified93.fb x.a x.b x.r := base.1.1.1
  have box : Unified93.boxes Batch64.boxB x.a x.b x.r := ch.1
  obtain ⟨p,f66,ch90,ch92⟩ := boxes_originalGuards2039 box
  exact ⟨p,f66,ch90,ch92,ch.2⟩

/-- Only the five named ORIGINAL predicates may be consumed.
    The pure executable bridge for each is a separate proof obligation. -/
theorem postFA_oldScalarPositive_excludes2039 {x : RankRow2039}
    (hit : (¬Batch64.boxA x.a x.b x.r) ∨
      Flow66.passes x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r ∨
      Charge90.passes x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r ∨
      Charge92.accepts x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r ∨
      Charge101.accepts x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r) :
    ¬ExactRowGuard2039 PostDPFA2039 x := by
  intro g
  obtain ⟨p,f66,c90,c92,c101⟩ := postFA_originalGuards2039 g
  rcases hit with hp|hf|h90|h92|h101
  · exact hp p
  · exact f66 hf
  · exact c90 h90
  · exact c92 h92
  · exact c101 h101

theorem postFB_oldScalarPositive_excludes2039 {x : RankRow2039}
    (hit : (¬Batch64.boxB x.a x.b x.r) ∨
      Flow66.passes x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r ∨
      Charge90.passes x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r ∨
      Charge92.accepts x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r ∨
      Charge101.accepts x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r) :
    ¬ExactRowGuard2039 PostDPFB2039 x := by
  intro g
  obtain ⟨p,f66,c90,c92,c101⟩ := postFB_originalGuards2039 g
  rcases hit with hp|hf|h90|h92|h101
  · exact hp p
  · exact f66 hf
  · exact c90 h90
  · exact c92 h92
  · exact c101 h101

#print axioms exactRow_hard2039
#print axioms exactRow_W1932039
#print axioms originalNotHard_excludes2039
#print axioms boxes_originalGuards2039
#print axioms postFA_originalGuards2039
#print axioms postFB_originalGuards2039
#print axioms postFA_oldScalarPositive_excludes2039
#print axioms postFB_oldScalarPositive_excludes2039
end RectangularH3.DotFiniteNarrow2039
