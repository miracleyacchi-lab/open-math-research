import Wave22CombinedResidual
import SteinerCatalog23

namespace RectangularH3.SubmissionWave23
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17
  SubmissionWave18 SubmissionWave19 SubmissionWave20 SubmissionWave21 SubmissionWave22
  ShortPencil ShortPlateau RectangularH3.OneSided.Many.Unary

abbrev NarrowCatalog23 (K : List ℕ) (n : ℕ) : Prop :=
  ∀ a b u, n<a → 4≤a → a≤b → 0<u → u+2<a →
    (b≤a+1 ∨ ShortPerfect.excess a b u < slope a b u (expected a b (b+u))) →
    ¬ Boundary.Matching.Covers a b (b+u) → ¬ SubmissionWave14.SlicedZero a b (b+u) →
    ¬ Wide.Certified a b (b+u) → ¬ Wide.OddCertified a b (b+u) → ¬ Tri.Certified a b (b+u) → ¬ Steiner.ExpandedBinaryCertified a b (b+u) →
    ¬ Steiner.CatalogCertified K a b (b+u) →
    GridSpan a b (b+u) (expected a b (b+u))

abbrev NearCatalog23 (K : List ℕ) : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    ¬ FourFirstGap a b c → ¬ SpareCovered a b c → ¬ AxisCovered a b c →
    ¬ FractionCovered a b c → ¬ RationalCovered a b c → ¬ PivotCovered a b c →
    ¬ TwinCovered a b c → ¬ UniformCovered a b c → ¬ EvenTwinCovered a b c →
    ¬ InitialFourCovered a b c → ¬ NewCover a b c → ¬ Wide.Certified a b c →
    ¬ Wide.OddCertified a b c → ¬ Tri.Certified a b c → ¬ Steiner.ExpandedBinaryCertified a b c → ¬ CoversThirdGap a b c →
    ¬ Steiner.CatalogCertified K a b c → GridSpan a b c (expected a b c)

abbrev LongCatalog23 (K : List ℕ) : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    ¬ SpareCovered a b c → ¬ AxisCovered a b c → ¬ Packet.Rotor.Frozen a b c →
    ¬ FractionCovered a b c → ¬ Packet.Triple.TotalKeys a b c →
    ¬ RationalCovered a b c → ¬ MidWave16.Covered a b c →
    ¬ PivotCovered a b c → ¬ MidWave16.Additional a b c →
    ¬ UniformCovered a b c → ¬ Packet.Mono.KeysAB a b c → ¬ Packet.Flex.Keys a b c →
    ¬ NewCover a b c → ¬ NewMiddle a b c → ¬ Wide.Certified a b c →
    ¬ Wide.OddCertified a b c → ¬ Tri.Certified a b c → ¬ Steiner.ExpandedBinaryCertified a b c → ¬ CoversThirdGap a b c →
    ¬ Steiner.CatalogCertified K a b c → GridSpan a b c (expected a b c)


theorem narrow_catalog_iff {K : List ℕ} (V : Steiner.CatalogSound K) (n : ℕ) :
    NarrowSteiner22 n ↔ NarrowCatalog23 K n := by
  constructor
  · intro h a b u hn ha hb hu hg he hc hz hp hodd htri hbin _
    exact h a b u hn ha hb hu hg he hc hz hp hodd htri hbin
  · intro h a b u hn ha hb hu hg he hc hz hp hodd htri hbin
    by_cases hcat : Steiner.CatalogCertified K a b (b+u)
    · exact Steiner.catalog_certified_grid V hcat
    · exact h a b u hn ha hb hu hg he hc hz hp hodd htri hbin hcat

theorem near_catalog_iff {K : List ℕ} (V : Steiner.CatalogSound K) :
    NearCombined22 ↔ NearCatalog23 K := by
  constructor
  · intro h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hodd htri hbin hgap _
    exact h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hodd htri hbin hgap
  · intro h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hodd htri hbin hgap
    by_cases hcat : Steiner.CatalogCertified K a b c
    · exact Steiner.catalog_certified_grid V hcat
    · exact h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hodd htri hbin hgap hcat

theorem long_catalog_iff {K : List ℕ} (V : Steiner.CatalogSound K) :
    LongCombined22 ↔ LongCatalog23 K := by
  constructor
  · intro h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri hbin hgap _
    exact h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri hbin hgap
  · intro h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri hbin hgap
    by_cases hcat : Steiner.CatalogCertified K a b c
    · exact Steiner.catalog_certified_grid V hcat
    · exact h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri hbin hgap hcat

theorem with_catalog23 {S : Prop} {K : List ℕ} (V : Steiner.CatalogSound K)
    (h : H3Exact ↔ (S ∧ NarrowSteiner22 12 ∧ NearCombined22 ∧ LongCombined22)) :
    H3Exact ↔ (S ∧ NarrowCatalog23 K 12 ∧ NearCatalog23 K ∧ LongCatalog23 K) := by
  rw [h,narrow_catalog_iff V,near_catalog_iff V,long_catalog_iff V]

theorem official_target_iff_catalog23 {K : List ℕ} (V : Steiner.CatalogSound K) :
    H3Exact ↔ (SmallRefined21 ∧ NarrowCatalog23 K 12 ∧ NearCatalog23 K ∧ LongCatalog23 K) :=
  with_catalog23 V official_target_iff_combined22

#print axioms official_target_iff_catalog23
end RectangularH3.SubmissionWave23
