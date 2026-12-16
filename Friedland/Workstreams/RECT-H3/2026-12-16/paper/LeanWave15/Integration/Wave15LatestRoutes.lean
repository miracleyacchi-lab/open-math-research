import Wave15RotorResidual
import AxisFractionGrid
import MidTripleAll

namespace RectangularH3.SubmissionWave15
open SubmissionWave14

def FractionCovered (a b c : ℕ) : Prop :=
  ∃ d g h q : ℕ, deficit a b c=L a b+d ∧ 2≤g ∧ 2≤h ∧ d=g*h ∧
    L a b=d*q+g ∧ h+2≤q ∧ g≤q+1 ∧ (q+1)*h+1≤b

theorem grid_fraction_covered {a b c : ℕ} (h : Strict a b c)
    (hc : FractionCovered a b c) : GridSpan a b c (expected a b c) := by
  rcases hc with ⟨d,g,k,q,hE,hg,hk,hd,hL,hq,hgq,hb⟩
  exact AxisGraph.strict_fraction h hE hg hk hd hL hq hgq hb

structure Wave15Ready : Prop where
  short39 : ShortSeed39
  short70 : ShortSeed70
  shortEight : ShortEightAfterFour
  shortAbove : SubmissionWave10.ShortSeedsAbove 8
  near : ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    ¬ FourFirstGap a b c → ¬ SpareCovered a b c → ¬ AxisCovered a b c →
    ¬ FractionCovered a b c → GridSpan a b c (expected a b c)
  long : ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    ¬ SpareCovered a b c → ¬ AxisCovered a b c → ¬ Packet.Rotor.Frozen a b c →
    ¬ FractionCovered a b c → ¬ Packet.Triple.TotalKeys a b c →
    GridSpan a b c (expected a b c)

theorem exact_iff_wave15_ready : H3Exact ↔ Wave15Ready := by
  constructor
  · intro h
    have H := exact_iff_final_checkpoint.mp h
    exact ⟨H.short39,H.short70,H.shortEight,H.shortAbove,
      fun a b c hs hr hL hU h4 hS hA _ => H.near a b c hs hr hL hU h4 hS hA,
      fun a b c hs hr hL hS hA hF _ _ => H.long a b c hs hr hL hS hA hF⟩
  · intro h
    apply exact_iff_final_checkpoint.mpr
    refine ⟨h.short39,h.short70,h.shortEight,h.shortAbove,?_,?_⟩
    · intro a b c hs hr hL hU h4 hS hA
      by_cases hF : FractionCovered a b c
      · exact grid_fraction_covered hs hF
      · exact h.near a b c hs hr hL hU h4 hS hA hF
    · intro a b c hs hr hL hS hA hF
      by_cases hf : FractionCovered a b c
      · exact grid_fraction_covered hs hf
      by_cases ht : Packet.Triple.TotalKeys a b c
      · exact Packet.Triple.grid_total hs ht
      · exact h.long a b c hs hr hL hS hA hF hf ht

#print axioms grid_fraction_covered
#print axioms exact_iff_wave15_ready
end RectangularH3.SubmissionWave15
