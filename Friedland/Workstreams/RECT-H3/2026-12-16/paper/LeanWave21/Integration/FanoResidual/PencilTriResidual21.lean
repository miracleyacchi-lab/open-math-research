import Wave21Residual
import PencilTriGate

namespace RectangularH3.SubmissionWave21
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17
  SubmissionWave18 SubmissionWave19 SubmissionWave20 ShortPencil ShortPlateau

abbrev NarrowTri21 (n : ℕ) : Prop :=
  ∀ a b u, n<a → 4≤a → a≤b → 0<u → u+2<a →
    (b≤a+1 ∨ ShortPerfect.excess a b u < slope a b u (expected a b (b+u))) →
    ¬ Boundary.Matching.Covers a b (b+u) → ¬ SubmissionWave14.SlicedZero a b (b+u) →
    ¬ Wide.Certified a b (b+u) → ¬ Wide.OddCertified a b (b+u) → ¬ Tri.Certified a b (b+u) →
    GridSpan a b (b+u) (expected a b (b+u))

abbrev NearTri21 : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    ¬ FourFirstGap a b c → ¬ SpareCovered a b c → ¬ AxisCovered a b c →
    ¬ FractionCovered a b c → ¬ RationalCovered a b c → ¬ PivotCovered a b c →
    ¬ TwinCovered a b c → ¬ UniformCovered a b c → ¬ EvenTwinCovered a b c →
    ¬ InitialFourCovered a b c → ¬ NewCover a b c → ¬ Wide.Certified a b c →
    ¬ Wide.OddCertified a b c → ¬ Tri.Certified a b c → GridSpan a b c (expected a b c)

abbrev LongTri21 : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    ¬ SpareCovered a b c → ¬ AxisCovered a b c → ¬ Packet.Rotor.Frozen a b c →
    ¬ FractionCovered a b c → ¬ Packet.Triple.TotalKeys a b c →
    ¬ RationalCovered a b c → ¬ MidWave16.Covered a b c →
    ¬ PivotCovered a b c → ¬ MidWave16.Additional a b c →
    ¬ UniformCovered a b c → ¬ Packet.Mono.KeysAB a b c → ¬ Packet.Flex.Keys a b c →
    ¬ NewCover a b c → ¬ NewMiddle a b c → ¬ Wide.Certified a b c →
    ¬ Wide.OddCertified a b c → ¬ Tri.Certified a b c → GridSpan a b c (expected a b c)


theorem narrow_tri_iff (n : ℕ) : NarrowOdd21 n ↔ NarrowTri21 n := by
  constructor
  · intro h a b u hn ha hb hu hg he hc hz hp hodd _
    exact h a b u hn ha hb hu hg he hc hz hp hodd
  · intro h a b u hn ha hb hu hg he hc hz hp hodd
    by_cases htri : Tri.Certified a b (b+u)
    · exact Tri.certified_grid htri
    · exact h a b u hn ha hb hu hg he hc hz hp hodd htri

theorem near_tri_iff : NearOdd21 ↔ NearTri21 := by
  constructor
  · intro h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hodd _
    exact h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hodd
  · intro h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hodd
    by_cases htri : Tri.Certified a b c
    · exact Tri.certified_grid htri
    · exact h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hodd htri

theorem long_tri_iff : LongOdd21 ↔ LongTri21 := by
  constructor
  · intro h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd _
    exact h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd
  · intro h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd
    by_cases htri : Tri.Certified a b c
    · exact Tri.certified_grid htri
    · exact h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri

theorem with_tri21 {S : Prop}
    (h : H3Exact ↔ (S ∧ NarrowOdd21 12 ∧ NearOdd21 ∧ LongOdd21)) :
    H3Exact ↔ (S ∧ NarrowTri21 12 ∧ NearTri21 ∧ LongTri21) := by
  rw [h,narrow_tri_iff,near_tri_iff,long_tri_iff]

theorem tri_separates_old :
    Tri.Certified 7 19 33 ∧ ¬ Wide.Certified 7 19 33 ∧ ¬ Wide.OddCertified 7 19 33 ∧
      ¬ Boundary.Matching.Covers 7 19 33 := by
  change Tri.Certified 7 19 33 ∧ ¬ Wide.Certified 7 19 33 ∧ ¬ Wide.OddCertified 7 19 33 ∧
    ¬ (Boundary.Matching.Gate 7 19 33 (expected 7 19 33) ∨
      Boundary.Matching.Gate 7 33 19 (expected 7 19 33) ∨
      Boundary.Matching.Gate 19 33 7 (expected 7 19 33))
  unfold Boundary.Matching.Gate
  decide +kernel

#print axioms with_tri21
#print axioms tri_separates_old
end RectangularH3.SubmissionWave21
