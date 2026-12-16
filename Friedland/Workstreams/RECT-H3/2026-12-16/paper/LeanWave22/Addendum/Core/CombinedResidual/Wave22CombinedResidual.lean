import Wave22SteinerResidual
import OneTailExact

namespace RectangularH3.SubmissionWave22
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17
  SubmissionWave18 SubmissionWave19 SubmissionWave20 SubmissionWave21 ShortPencil ShortPlateau
open RectangularH3.OneSided.Many.Unary

abbrev NearCombined22 : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    ¬ FourFirstGap a b c → ¬ SpareCovered a b c → ¬ AxisCovered a b c →
    ¬ FractionCovered a b c → ¬ RationalCovered a b c → ¬ PivotCovered a b c →
    ¬ TwinCovered a b c → ¬ UniformCovered a b c → ¬ EvenTwinCovered a b c →
    ¬ InitialFourCovered a b c → ¬ NewCover a b c → ¬ Wide.Certified a b c →
    ¬ Wide.OddCertified a b c → ¬ Tri.Certified a b c → ¬ Steiner.ExpandedBinaryCertified a b c → ¬ CoversThirdGap a b c → GridSpan a b c (expected a b c)

abbrev LongCombined22 : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    ¬ SpareCovered a b c → ¬ AxisCovered a b c → ¬ Packet.Rotor.Frozen a b c →
    ¬ FractionCovered a b c → ¬ Packet.Triple.TotalKeys a b c →
    ¬ RationalCovered a b c → ¬ MidWave16.Covered a b c →
    ¬ PivotCovered a b c → ¬ MidWave16.Additional a b c →
    ¬ UniformCovered a b c → ¬ Packet.Mono.KeysAB a b c → ¬ Packet.Flex.Keys a b c →
    ¬ NewCover a b c → ¬ NewMiddle a b c → ¬ Wide.Certified a b c →
    ¬ Wide.OddCertified a b c → ¬ Tri.Certified a b c → ¬ Steiner.ExpandedBinaryCertified a b c → ¬ CoversThirdGap a b c → GridSpan a b c (expected a b c)


theorem near_combined_iff : NearSteiner22 ↔ NearCombined22 := by
  constructor
  · intro h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hodd htri hbin _
    exact h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hodd htri hbin
  · intro h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hodd htri hbin
    by_cases hgap : CoversThirdGap a b c
    · exact covers_third_gap_grid hs hgap
    · exact h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hodd htri hbin hgap

theorem long_combined_iff : LongSteiner22 ↔ LongCombined22 := by
  constructor
  · intro h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri hbin _
    exact h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri hbin
  · intro h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri hbin
    by_cases hgap : CoversThirdGap a b c
    · exact covers_third_gap_grid hs hgap
    · exact h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri hbin hgap

theorem with_third_gap22 {S : Prop}
    (h : H3Exact ↔ (S ∧ NarrowSteiner22 12 ∧ NearSteiner22 ∧ LongSteiner22)) :
    H3Exact ↔ (S ∧ NarrowSteiner22 12 ∧ NearCombined22 ∧ LongCombined22) := by
  rw [h,near_combined_iff,long_combined_iff]

theorem official_target_iff_combined22 :
    H3Exact ↔ (SmallRefined21 ∧ NarrowSteiner22 12 ∧ NearCombined22 ∧ LongCombined22) :=
  with_third_gap22 official_target_iff_steiner22

#print axioms official_target_iff_combined22
end RectangularH3.SubmissionWave22
