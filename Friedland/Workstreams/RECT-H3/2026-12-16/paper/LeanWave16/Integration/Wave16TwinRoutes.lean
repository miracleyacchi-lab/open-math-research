import Wave16AddedRoutes
import A4TwinExact

namespace RectangularH3.SubmissionWave16
open SubmissionWave14 SubmissionWave15

def TwinCovered (a b c : ℕ) : Prop := a=4 ∧ c=b+4 ∧ 4∣b

theorem grid_twin_covered {a b c : ℕ} (h : Strict a b c)
    (ht : TwinCovered a b c) : GridSpan a b c (expected a b c) := by
  obtain ⟨rfl,rfl,hd⟩ := ht
  exact OneSided.Twin.second_gap_four b h.ordered₁ hd

structure TwinResidual : Prop where
  small : SmallShort
  above12 : SubmissionWave10.ShortSeedsAbove 12
  near : ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    ¬ FourFirstGap a b c → ¬ SpareCovered a b c → ¬ AxisCovered a b c →
    ¬ FractionCovered a b c → ¬ RationalCovered a b c → ¬ PivotCovered a b c →
    ¬ TwinCovered a b c → GridSpan a b c (expected a b c)
  long : LongFinal

theorem exact_iff_twin_residual : H3Exact ↔ TwinResidual := by
  constructor
  · intro h
    have H := exact_iff_added_residual.mp h
    exact ⟨H.small,H.above12,fun a b c hs hr hL hU h4 hS hA hF hR hp _ =>
      H.near a b c hs hr hL hU h4 hS hA hF hR hp,H.long⟩
  · intro h
    apply exact_iff_added_residual.mpr
    refine ⟨h.small,h.above12,?_,h.long⟩
    intro a b c hs hr hL hU h4 hS hA hF hR hp
    by_cases ht : TwinCovered a b c
    · exact grid_twin_covered hs ht
    · exact h.near a b c hs hr hL hU h4 hS hA hF hR hp ht

#print axioms grid_twin_covered
#print axioms exact_iff_twin_residual
end RectangularH3.SubmissionWave16
