import Wave22CombinedResidual

namespace RectangularH3.SubmissionWave26
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17
  SubmissionWave18 SubmissionWave19 SubmissionWave20 SubmissionWave21 SubmissionWave22
  ShortPencil ShortPlateau RectangularH3.OneSided.Many.Unary

abbrev NarrowGate26 (G : ℕ → ℕ → ℕ → Prop) (n : ℕ) : Prop :=
  ∀ a b u, n<a → 4≤a → a≤b → 0<u → u+2<a →
    (b≤a+1 ∨ ShortPerfect.excess a b u < slope a b u (expected a b (b+u))) →
    ¬ Boundary.Matching.Covers a b (b+u) → ¬ SubmissionWave14.SlicedZero a b (b+u) →
    ¬ Wide.Certified a b (b+u) → ¬ Wide.OddCertified a b (b+u) → ¬ Tri.Certified a b (b+u) → ¬ Steiner.ExpandedBinaryCertified a b (b+u) →
    ¬ G a b (b+u) →
    GridSpan a b (b+u) (expected a b (b+u))

abbrev NearGate26 (G : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    ¬ FourFirstGap a b c → ¬ SpareCovered a b c → ¬ AxisCovered a b c →
    ¬ FractionCovered a b c → ¬ RationalCovered a b c → ¬ PivotCovered a b c →
    ¬ TwinCovered a b c → ¬ UniformCovered a b c → ¬ EvenTwinCovered a b c →
    ¬ InitialFourCovered a b c → ¬ NewCover a b c → ¬ Wide.Certified a b c →
    ¬ Wide.OddCertified a b c → ¬ Tri.Certified a b c → ¬ Steiner.ExpandedBinaryCertified a b c → ¬ CoversThirdGap a b c →
    ¬ G a b c → GridSpan a b c (expected a b c)

abbrev LongGate26 (G : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    ¬ SpareCovered a b c → ¬ AxisCovered a b c → ¬ Packet.Rotor.Frozen a b c →
    ¬ FractionCovered a b c → ¬ Packet.Triple.TotalKeys a b c →
    ¬ RationalCovered a b c → ¬ MidWave16.Covered a b c →
    ¬ PivotCovered a b c → ¬ MidWave16.Additional a b c →
    ¬ UniformCovered a b c → ¬ Packet.Mono.KeysAB a b c → ¬ Packet.Flex.Keys a b c →
    ¬ NewCover a b c → ¬ NewMiddle a b c → ¬ Wide.Certified a b c →
    ¬ Wide.OddCertified a b c → ¬ Tri.Certified a b c → ¬ Steiner.ExpandedBinaryCertified a b c → ¬ CoversThirdGap a b c →
    ¬ G a b c → GridSpan a b c (expected a b c)


theorem narrow_gate_iff {G : ℕ → ℕ → ℕ → Prop} (V : ∀ a b c, G a b c → GridSpan a b c (expected a b c)) (n : ℕ) :
    NarrowSteiner22 n ↔ NarrowGate26 G n := by
  constructor
  · intro h a b u hn ha hb hu hg he hc hz hp hodd htri hbin _
    exact h a b u hn ha hb hu hg he hc hz hp hodd htri hbin
  · intro h a b u hn ha hb hu hg he hc hz hp hodd htri hbin
    by_cases hcat : G a b (b+u)
    · exact V _ _ _ hcat
    · exact h a b u hn ha hb hu hg he hc hz hp hodd htri hbin hcat

theorem near_gate_iff {G : ℕ → ℕ → ℕ → Prop} (V : ∀ a b c, G a b c → GridSpan a b c (expected a b c)) :
    NearCombined22 ↔ NearGate26 G := by
  constructor
  · intro h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hodd htri hbin hgap _
    exact h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hodd htri hbin hgap
  · intro h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hodd htri hbin hgap
    by_cases hcat : G a b c
    · exact V _ _ _ hcat
    · exact h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hodd htri hbin hgap hcat

theorem long_gate_iff {G : ℕ → ℕ → ℕ → Prop} (V : ∀ a b c, G a b c → GridSpan a b c (expected a b c)) :
    LongCombined22 ↔ LongGate26 G := by
  constructor
  · intro h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri hbin hgap _
    exact h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri hbin hgap
  · intro h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri hbin hgap
    by_cases hcat : G a b c
    · exact V _ _ _ hcat
    · exact h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri hbin hgap hcat

theorem with_gate26 {S : Prop} {G : ℕ → ℕ → ℕ → Prop} (V : ∀ a b c, G a b c → GridSpan a b c (expected a b c))
    (h : H3Exact ↔ (S ∧ NarrowSteiner22 12 ∧ NearCombined22 ∧ LongCombined22)) :
    H3Exact ↔ (S ∧ NarrowGate26 G 12 ∧ NearGate26 G ∧ LongGate26 G) := by
  rw [h,narrow_gate_iff V,near_gate_iff V,long_gate_iff V]

theorem official_target_iff_gate26 {G : ℕ → ℕ → ℕ → Prop} (V : ∀ a b c, G a b c → GridSpan a b c (expected a b c)) :
    H3Exact ↔ (SmallRefined21 ∧ NarrowGate26 G 12 ∧ NearGate26 G ∧ LongGate26 G) :=
  with_gate26 V official_target_iff_combined22

#print axioms official_target_iff_gate26
end RectangularH3.SubmissionWave26
