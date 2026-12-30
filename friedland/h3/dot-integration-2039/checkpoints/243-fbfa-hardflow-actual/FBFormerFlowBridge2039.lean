import FBFormerFlowNumeric2039
import FBPostDPOldScopeProjection2039
import FinitePostDPExecutableBridge2039

/-! SOURCE-ONLY exact positive original Flow66 guard exclusion.
    The original gate already appears in Unified93.boxes, so no geometry
    import or new paid cut. No new enumeration. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

theorem formerFlowScale_eq2039 : FormerFlowNumeric.scale = H3Flow66.scale := rfl
theorem formerFlowLight_eq2039 : FormerFlowNumeric.light = H3Flow66.light := rfl
theorem formerFlowRoom_eq2039 : FormerFlowNumeric.room = H3Flow66.room := rfl
theorem formerFlowFree_eq2039 : FormerFlowNumeric.Free = H3Flow66.Free := rfl
theorem formerFlowSingle_eq2039 : FormerFlowNumeric.Single = H3Flow66.Single := rfl
theorem formerFlowDouble_eq2039 : FormerFlowNumeric.Double = H3Flow66.Double := rfl

theorem formerFlowQuota_eq2039 : FormerFlowNumeric.quota = Flow66.quota := by
  funext a c r k h
  unfold FormerFlowNumeric.quota Flow66.quota
  rw [Nat.ceilDiv_eq_add_pred_div]

theorem formerFlowGate_eq2039 : FormerFlowNumeric.gate = Flow66.gate := by
  funext a b c r
  unfold FormerFlowNumeric.gate Flow66.gate
  dsimp only
  rw [LNumeric_eq2039,formerFlowFree_eq2039,formerFlowSingle_eq2039,
    formerFlowDouble_eq2039,formerFlowQuota_eq2039]

theorem formerFlowPasses_eq2039 : FormerFlowNumeric.passes = Flow66.passes := by
  funext a b c r
  unfold FormerFlowNumeric.passes Flow66.passes
  rw [formerFlowGate_eq2039]

/-- Actual original passes uses the same supplied r and literal cHigh.
    No independent rank recomputation, no dropped axis permutation. -/
theorem formerFlowHit_sound2039 (x : RankRow2039)
    (h : FormerFlowNumeric.hit2039 x=true) :
    Flow66.passes x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r := by
  unfold FormerFlowNumeric.hit2039 at h
  have p := of_decide_eq_true h
  rw [formerFlowPasses_eq2039,rankHighNumeric_eq2039] at p
  exact p

theorem formerFlow_oldSoundA2039 :
    ∀ x, FormerFlowNumeric.hit2039 x=true → ¬ExactRowGuard2039 PostDPFA2039 x := by
  intro x h g
  exact (postFA_originalGuards2039 g).2.1 (formerFlowHit_sound2039 x h)

theorem formerFlow_oldSoundB2039 :
    ∀ x, FormerFlowNumeric.hit2039 x=true → ¬ExactRowGuard2039 PostDPFB2039 x := by
  intro x h g
  exact (postFB_originalGuards2039 g).2.1 (formerFlowHit_sound2039 x h)

#print axioms formerFlowScale_eq2039
#print axioms formerFlowLight_eq2039
#print axioms formerFlowRoom_eq2039
#print axioms formerFlowFree_eq2039
#print axioms formerFlowSingle_eq2039
#print axioms formerFlowDouble_eq2039
#print axioms formerFlowQuota_eq2039
#print axioms formerFlowGate_eq2039
#print axioms formerFlowPasses_eq2039
#print axioms formerFlowHit_sound2039
#print axioms formerFlow_oldSoundA2039
#print axioms formerFlow_oldSoundB2039
end RectangularH3.DotFiniteNarrow2039
