import Wave16ExactBase
import AxisRationalGrid

namespace RectangularH3.SubmissionWave16
open SubmissionWave14 SubmissionWave15

def RationalCovered (a b c : ℕ) : Prop :=
  ∃ d g h q u : ℕ, deficit a b c=L a b+d ∧ 2≤g ∧ 2≤h ∧ d=g*h ∧
    L a b=d*q+g*u ∧ h+u+1≤q ∧ g*u≤q+1 ∧ 1≤u ∧ (q+1)*h+u≤b

theorem grid_rational_covered {a b c : ℕ} (h : Strict a b c)
    (hc : RationalCovered a b c) : GridSpan a b c (expected a b c) := by
  obtain ⟨d,g,k,q,u,hE,hg,hk,hd,hL,hq,hgq,hu,hb⟩ := hc
  exact AxisGraph.strict_rational h hE hg hk hd hL hq hgq hu hb

structure RationalResidual : Prop where
  small : SmallShort
  above12 : SubmissionWave10.ShortSeedsAbove 12
  near : ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    ¬ FourFirstGap a b c → ¬ SpareCovered a b c → ¬ AxisCovered a b c →
    ¬ FractionCovered a b c → ¬ RationalCovered a b c →
    GridSpan a b c (expected a b c)
  long : ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    ¬ SpareCovered a b c → ¬ AxisCovered a b c → ¬ Packet.Rotor.Frozen a b c →
    ¬ FractionCovered a b c → ¬ Packet.Triple.TotalKeys a b c →
    ¬ RationalCovered a b c → GridSpan a b c (expected a b c)

theorem exact_iff_rational_residual : H3Exact ↔ RationalResidual := by
  constructor
  · intro h
    have H := exact_iff_base.mp h
    exact ⟨H.small,H.above12,
      fun a b c hs hr hL hU h4 hS hA hF _ => H.near a b c hs hr hL hU h4 hS hA hF,
      fun a b c hs hr hL hS hA hr' hF hT _ => H.long a b c hs hr hL hS hA hr' hF hT⟩
  · intro h
    apply exact_iff_base.mpr
    refine ⟨h.small,h.above12,?_,?_⟩
    · intro a b c hs hr hL hU h4 hS hA hF
      by_cases hR : RationalCovered a b c
      · exact grid_rational_covered hs hR
      · exact h.near a b c hs hr hL hU h4 hS hA hF hR
    · intro a b c hs hr hL hS hA hr' hF hT
      by_cases hR : RationalCovered a b c
      · exact grid_rational_covered hs hR
      · exact h.long a b c hs hr hL hS hA hr' hF hT hR

#print axioms grid_rational_covered
#print axioms exact_iff_rational_residual
end RectangularH3.SubmissionWave16
