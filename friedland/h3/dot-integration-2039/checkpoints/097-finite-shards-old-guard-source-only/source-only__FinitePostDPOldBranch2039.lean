import FinitePostDPEnumeration2039

/-! SOURCE-ONLY literal former-cut exclusions for a practical row-partition
    proof. A positive original witness excludes a row; lack of a witness
    never excludes it. No geometric theorem or numeric candidate census. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

/-- The four original forbidden roster families, preserving the conditional
    gcd side of the mixed-collision guard. -/
def LiteralOldHit2039 (x : RankRow2039) : Prop :=
  (Nat.gcd x.a x.r≤2 ∧ mixedCollisionShortHit1225 x.a x.b (smallRankHigh0225 x.a x.b x.r)) ∨
  rosterOneMarkedHit0031 x.a x.b (smallRankHigh0225 x.a x.b x.r) ∨
  rosterEitherMarkedHit1007 x.a x.b (smallRankHigh0225 x.a x.b x.r) ∨
  rosterAnyMarkLongHit1019 x.a x.b (smallRankHigh0225 x.a x.b x.r)

theorem literalOldHit_excludes2039 {B : Scope} {x : RankRow2039}
    (hit : LiteralOldHit2039 x) : ¬ExactRowGuard2039 B x := by
  intro guard
  obtain ⟨_,_,_,mixed,one,either,any⟩ := guard
  rcases hit with h|h|h|h
  · exact mixed h.1 h.2
  · exact one h
  · exact either h
  · exact any h

/-- Root988.lean restBox already forbids exactly paid985 at cHigh. -/
theorem beyond_no_paid9852039 {B : Scope} {a b r : Nat}
    (h : beyond B a b r) : ¬RectangularH3.Upper.Ridge.FC.paid985 a b (smallRankHigh0225 a b r) :=
  h.1.2

/-- In particular, every original Bank29.by89 witness is excluded, not just
    those appearing in a candidate scan. -/
theorem beyond_no_Bank892039 {B : Scope} {a b r : Nat}
    (h : beyond B a b r) : ¬Bank29.by89 a b (smallRankHigh0225 a b r) :=
  fun hit => beyond_no_paid9852039 h (.inr hit)

theorem postFA_paid985_excludes2039 {x : RankRow2039}
    (hit : RectangularH3.Upper.Ridge.FC.paid985 x.a x.b (smallRankHigh0225 x.a x.b x.r)) :
    ¬ExactRowGuard2039 PostDPFA2039 x := by
  intro guard
  have base : beyond Unified109.finiteA x.a x.b x.r := guard.1.1.1.1.1
  exact beyond_no_paid9852039 base hit

theorem postFB_paid985_excludes2039 {x : RankRow2039}
    (hit : RectangularH3.Upper.Ridge.FC.paid985 x.a x.b (smallRankHigh0225 x.a x.b x.r)) :
    ¬ExactRowGuard2039 PostDPFB2039 x := by
  intro guard
  have base : beyond (Charge101.unmetBox Unified93.fb) x.a x.b x.r := guard.1.1.1.1.1
  exact beyond_no_paid9852039 base hit

/-- Literal Charge101.unmetBox uses r, NOT an independently guessed rank.
    Its original predicate was recovered from Remainder269 and raw AST.
    Do not silently replace accepts a b c r with a rounded candidate test. -/
theorem postFB_charge101_excludes2039 {x : RankRow2039}
    (hit : Charge101.accepts x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r) :
    ¬ExactRowGuard2039 PostDPFB2039 x := by
  intro guard
  have base : beyond (Charge101.unmetBox Unified93.fb) x.a x.b x.r := guard.1.1.1.1.1
  have forbid : ¬Charge101.accepts x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r := base.1.1.1.2
  exact forbid hit

/-- Independent checker protocols can prove only their own positive old
    families and feed the exact global row partition soundness. -/
theorem oldCheckSoundA2039 (check : RankRow2039 → Bool)
    (sound : ∀ x, check x=true → LiteralOldHit2039 x ∨
      RectangularH3.Upper.Ridge.FC.paid985 x.a x.b (smallRankHigh0225 x.a x.b x.r)) :
    ∀ x, check x=true → ¬ExactRowGuard2039 PostDPFA2039 x := by
  intro x h
  rcases sound x h with h|h
  · exact literalOldHit_excludes2039 h
  · exact postFA_paid985_excludes2039 h

theorem oldCheckSoundB2039 (check : RankRow2039 → Bool)
    (sound : ∀ x, check x=true → LiteralOldHit2039 x ∨
      RectangularH3.Upper.Ridge.FC.paid985 x.a x.b (smallRankHigh0225 x.a x.b x.r) ∨
      Charge101.accepts x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r) :
    ∀ x, check x=true → ¬ExactRowGuard2039 PostDPFB2039 x := by
  intro x h
  rcases sound x h with h|h|h
  · exact literalOldHit_excludes2039 h
  · exact postFB_paid985_excludes2039 h
  · exact postFB_charge101_excludes2039 h

#print axioms literalOldHit_excludes2039
#print axioms beyond_no_paid9852039
#print axioms beyond_no_Bank892039
#print axioms postFA_paid985_excludes2039
#print axioms postFB_paid985_excludes2039
#print axioms postFB_charge101_excludes2039
#print axioms oldCheckSoundA2039
#print axioms oldCheckSoundB2039
end RectangularH3.DotFiniteNarrow2039
