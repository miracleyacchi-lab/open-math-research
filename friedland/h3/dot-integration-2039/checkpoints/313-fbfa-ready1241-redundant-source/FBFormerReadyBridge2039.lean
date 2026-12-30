import FBFormerReadyNumeric2039
import FBFormerCheckedSmallBridge2039

/-! SOURCE ONLY: literal done1275 exclusion via its original ready1241
    branch. No actual GridSpan proof is repeated; no negative-check inference. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

theorem formerReadyK715_eq2039 : FormerReadyNumeric.K715 = ThirdV.K715 := rfl
theorem formerReadyCorr715_eq2039 : FormerReadyNumeric.Corr715 = ThirdV.Corr715 := rfl

theorem formerReady_hit2039 (x : RankRow2039)
    (h : FormerReadyNumeric.hit2039 x=true)
    (w : literalFiniteWindow0031 x.a x.b x.r) :
    ready1241 x.a x.b (smallRankHigh0225 x.a x.b x.r) := by
  unfold FormerReadyNumeric.hit2039 at h
  dsimp only at h
  obtain ⟨_,pos,corr⟩ := of_decide_eq_true h
  rw [LNumeric_eq2039] at pos corr
  rw [formerReadyCorr715_eq2039] at corr
  unfold ready1241
  dsimp only
  rw [formerCheckedDeficit_eq2039 w,formerCheckedExpected_eq2039 w]
  exact ⟨pos,corr⟩

theorem formerReady_oldSoundA2039 :
    ∀ x, FormerReadyNumeric.hit2039 x=true → ¬ExactRowGuard2039 PostDPFA2039 x := by
  intro x h guard
  have ready := formerReady_hit2039 x h guard.2.1
  exact guard.1.1.2 (.inr (.inl ready))

#print axioms formerReadyK715_eq2039
#print axioms formerReadyCorr715_eq2039
#print axioms formerReady_hit2039
#print axioms formerReady_oldSoundA2039
end RectangularH3.DotFiniteNarrow2039
