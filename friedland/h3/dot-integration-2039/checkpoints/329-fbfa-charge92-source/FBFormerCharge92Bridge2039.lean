import FBFormerCharge92Numeric2039
import FBFormerFlowBridge2039

/-! SOURCE ONLY exact original Gate92 equality and positive prior Charge92
    scope exclusion. Reuses accepted Flow light/scale and exact rank-high;
    no new GridSpan or roster proof or table evaluation. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

theorem formerCharge92Levels_eq2039 :
    FormerCharge92Numeric.Levels = Cells92.Layout92.Levels := rfl

theorem formerCharge92Gate_eq2039 :
    FormerCharge92Numeric.Gate92 = Cells92.Layout92.Gate92 := rfl

theorem formerCharge92_accepts2039 (x : RankRow2039)
    (h : FormerCharge92Numeric.hit2039 x=true) :
    Charge92.accepts x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r := by
  unfold FormerCharge92Numeric.hit2039 at h
  obtain ⟨β,_,hit⟩ := List.any_eq_true.mp h
  have gate := of_decide_eq_true hit
  rw [formerCharge92Gate_eq2039,rankHighNumeric_eq2039] at gate
  exact ⟨β,gate⟩

theorem formerCharge92_oldSoundA2039 :
    ∀ x, FormerCharge92Numeric.hit2039 x=true → ¬ExactRowGuard2039 PostDPFA2039 x := by
  intro x h guard
  exact (postFA_originalGuards2039 guard).2.2.2.1 (formerCharge92_accepts2039 x h)

theorem formerCharge92_oldSoundB2039 :
    ∀ x, FormerCharge92Numeric.hit2039 x=true → ¬ExactRowGuard2039 PostDPFB2039 x := by
  intro x h guard
  exact (postFB_originalGuards2039 guard).2.2.2.1 (formerCharge92_accepts2039 x h)

#print axioms formerCharge92Levels_eq2039
#print axioms formerCharge92Gate_eq2039
#print axioms formerCharge92_accepts2039
#print axioms formerCharge92_oldSoundA2039
#print axioms formerCharge92_oldSoundB2039
end RectangularH3.DotFiniteNarrow2039
