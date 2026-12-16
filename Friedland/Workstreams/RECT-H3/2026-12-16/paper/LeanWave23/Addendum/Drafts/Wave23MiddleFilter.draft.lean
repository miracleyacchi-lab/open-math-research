import Wave23CatalogResidual

namespace RectangularH3.SubmissionWave23
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17
  SubmissionWave18 SubmissionWave19 SubmissionWave20 SubmissionWave21 SubmissionWave22
  ShortPencil ShortPlateau
open RectangularH3.OneSided.Many.Unary

abbrev LongFiltered23 (Gate : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    ¬ SpareCovered a b c → ¬ AxisCovered a b c → ¬ Packet.Rotor.Frozen a b c →
    ¬ FractionCovered a b c → ¬ Packet.Triple.TotalKeys a b c →
    ¬ RationalCovered a b c → ¬ MidWave16.Covered a b c →
    ¬ PivotCovered a b c → ¬ MidWave16.Additional a b c →
    ¬ UniformCovered a b c → ¬ Packet.Mono.KeysAB a b c → ¬ Packet.Flex.Keys a b c →
    ¬ NewCover a b c → ¬ NewMiddle a b c → ¬ Wide.Certified a b c →
    ¬ Wide.OddCertified a b c → ¬ Tri.Certified a b c → ¬ Steiner.ExpandedBinaryCertified a b c → ¬ CoversThirdGap a b c → ¬ Gate a b c → GridSpan a b c (expected a b c)

theorem long_filter_iff {Gate : ℕ → ℕ → ℕ → Prop}
    (sound : ∀ a b c, Strict a b c → Gate a b c → GridSpan a b c (expected a b c)) :
    LongCombined22 ↔ LongFiltered23 Gate := by
  constructor
  · intro h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri hbin hgap _
    exact h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri hbin hgap
  · intro h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri hbin hgap
    by_cases hg : Gate a b c
    · exact sound a b c hs hg
    · exact h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri hbin hgap hg

theorem with_long_filter23 {S N P : Prop} {Gate : ℕ → ℕ → ℕ → Prop}
    (h : H3Exact ↔ (S ∧ N ∧ P ∧ LongCombined22))
    (sound : ∀ a b c, Strict a b c → Gate a b c → GridSpan a b c (expected a b c)) :
    H3Exact ↔ (S ∧ N ∧ P ∧ LongFiltered23 Gate) := by
  rw [h,long_filter_iff sound]

abbrev LongCatalogFiltered23 (K : List ℕ) (Gate : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    ¬ SpareCovered a b c → ¬ AxisCovered a b c → ¬ Packet.Rotor.Frozen a b c →
    ¬ FractionCovered a b c → ¬ Packet.Triple.TotalKeys a b c →
    ¬ RationalCovered a b c → ¬ MidWave16.Covered a b c →
    ¬ PivotCovered a b c → ¬ MidWave16.Additional a b c →
    ¬ UniformCovered a b c → ¬ Packet.Mono.KeysAB a b c → ¬ Packet.Flex.Keys a b c →
    ¬ NewCover a b c → ¬ NewMiddle a b c → ¬ Wide.Certified a b c →
    ¬ Wide.OddCertified a b c → ¬ Tri.Certified a b c → ¬ Steiner.ExpandedBinaryCertified a b c → ¬ CoversThirdGap a b c → ¬ Steiner.CatalogCertified K a b c → ¬ Gate a b c → GridSpan a b c (expected a b c)

theorem long_catalog_filter_iff {Gate : ℕ → ℕ → ℕ → Prop} {K : List ℕ}
    (sound : ∀ a b c, Strict a b c → Gate a b c → GridSpan a b c (expected a b c)) :
    LongCatalog23 K ↔ LongCatalogFiltered23 K Gate := by
  constructor
  · intro h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri hbin hgap hcat _
    exact h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri hbin hgap hcat
  · intro h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri hbin hgap hcat
    by_cases hg : Gate a b c
    · exact sound a b c hs hg
    · exact h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri hbin hgap hcat hg

theorem with_catalog_longfilter23 {S : Prop} {Gate : ℕ → ℕ → ℕ → Prop} {K : List ℕ}
    (h : H3Exact ↔ (S ∧ NarrowCatalog23 K 12 ∧ NearCatalog23 K ∧ LongCatalog23 K))
    (sound : ∀ a b c, Strict a b c → Gate a b c → GridSpan a b c (expected a b c)) :
    H3Exact ↔ (S ∧ NarrowCatalog23 K 12 ∧ NearCatalog23 K ∧ LongCatalogFiltered23 K Gate) := by
  rw [h,long_catalog_filter_iff sound]


#print axioms with_catalog_longfilter23
end RectangularH3.SubmissionWave23
