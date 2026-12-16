import Wave21SmallRefined
import BinaryExpandedGate22

namespace RectangularH3.SubmissionWave22
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17
  SubmissionWave18 SubmissionWave19 SubmissionWave20 SubmissionWave21 ShortPencil ShortPlateau

abbrev NarrowSteiner22 (n : ℕ) : Prop :=
  ∀ a b u, n<a → 4≤a → a≤b → 0<u → u+2<a →
    (b≤a+1 ∨ ShortPerfect.excess a b u < slope a b u (expected a b (b+u))) →
    ¬ Boundary.Matching.Covers a b (b+u) → ¬ SubmissionWave14.SlicedZero a b (b+u) →
    ¬ Wide.Certified a b (b+u) → ¬ Wide.OddCertified a b (b+u) → ¬ Tri.Certified a b (b+u) → ¬ Steiner.ExpandedBinaryCertified a b (b+u) →
    GridSpan a b (b+u) (expected a b (b+u))

abbrev NearSteiner22 : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    ¬ FourFirstGap a b c → ¬ SpareCovered a b c → ¬ AxisCovered a b c →
    ¬ FractionCovered a b c → ¬ RationalCovered a b c → ¬ PivotCovered a b c →
    ¬ TwinCovered a b c → ¬ UniformCovered a b c → ¬ EvenTwinCovered a b c →
    ¬ InitialFourCovered a b c → ¬ NewCover a b c → ¬ Wide.Certified a b c →
    ¬ Wide.OddCertified a b c → ¬ Tri.Certified a b c → ¬ Steiner.ExpandedBinaryCertified a b c → GridSpan a b c (expected a b c)

abbrev LongSteiner22 : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    ¬ SpareCovered a b c → ¬ AxisCovered a b c → ¬ Packet.Rotor.Frozen a b c →
    ¬ FractionCovered a b c → ¬ Packet.Triple.TotalKeys a b c →
    ¬ RationalCovered a b c → ¬ MidWave16.Covered a b c →
    ¬ PivotCovered a b c → ¬ MidWave16.Additional a b c →
    ¬ UniformCovered a b c → ¬ Packet.Mono.KeysAB a b c → ¬ Packet.Flex.Keys a b c →
    ¬ NewCover a b c → ¬ NewMiddle a b c → ¬ Wide.Certified a b c →
    ¬ Wide.OddCertified a b c → ¬ Tri.Certified a b c → ¬ Steiner.ExpandedBinaryCertified a b c → GridSpan a b c (expected a b c)


theorem narrow_steiner_iff (n : ℕ) : NarrowTri21 n ↔ NarrowSteiner22 n := by
  constructor
  · intro h a b u hn ha hb hu hg he hc hz hp hodd htri _
    exact h a b u hn ha hb hu hg he hc hz hp hodd htri
  · intro h a b u hn ha hb hu hg he hc hz hp hodd htri
    by_cases hbS : Steiner.ExpandedBinaryCertified a b (b+u)
    · exact Steiner.expanded_binary_certified_grid hbS
    · exact h a b u hn ha hb hu hg he hc hz hp hodd htri hbS

theorem near_steiner_iff : NearTri21 ↔ NearSteiner22 := by
  constructor
  · intro h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hodd htri _
    exact h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hodd htri
  · intro h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hodd htri
    by_cases hbS : Steiner.ExpandedBinaryCertified a b c
    · exact Steiner.expanded_binary_certified_grid hbS
    · exact h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hodd htri hbS

theorem long_steiner_iff : LongTri21 ↔ LongSteiner22 := by
  constructor
  · intro h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri _
    exact h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri
  · intro h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri
    by_cases hbS : Steiner.ExpandedBinaryCertified a b c
    · exact Steiner.expanded_binary_certified_grid hbS
    · exact h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri hbS

theorem with_steiner22 {S : Prop}
    (h : H3Exact ↔ (S ∧ NarrowTri21 12 ∧ NearTri21 ∧ LongTri21)) :
    H3Exact ↔ (S ∧ NarrowSteiner22 12 ∧ NearSteiner22 ∧ LongSteiner22) := by
  rw [h,narrow_steiner_iff,near_steiner_iff,long_steiner_iff]

theorem official_target_iff_steiner22 :
    H3Exact ↔ (SmallRefined21 ∧ NarrowSteiner22 12 ∧ NearSteiner22 ∧ LongSteiner22) :=
  with_steiner22 official_target_iff_refined21

#print axioms official_target_iff_steiner22
end RectangularH3.SubmissionWave22
