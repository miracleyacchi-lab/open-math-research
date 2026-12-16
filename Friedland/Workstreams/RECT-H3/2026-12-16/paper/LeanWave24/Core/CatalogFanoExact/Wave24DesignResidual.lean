import Wave23CatalogResidual
import SteinerExtendedCatalog23
import SteinerFanoGate23

namespace RectangularH3.SubmissionWave24
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17
  SubmissionWave18 SubmissionWave19 SubmissionWave20 SubmissionWave21 SubmissionWave22
  SubmissionWave23 ShortPencil ShortPlateau RectangularH3.OneSided.Many.Unary

abbrev NarrowDesign24 (K : List ℕ) (G : ℕ → ℕ → ℕ → Prop) (n : ℕ) : Prop :=
  ∀ a b u, n<a → 4≤a → a≤b → 0<u → u+2<a →
    (b≤a+1 ∨ ShortPerfect.excess a b u < slope a b u (expected a b (b+u))) →
    ¬ Boundary.Matching.Covers a b (b+u) → ¬ SubmissionWave14.SlicedZero a b (b+u) →
    ¬ Wide.Certified a b (b+u) → ¬ Wide.OddCertified a b (b+u) → ¬ Tri.Certified a b (b+u) → ¬ Steiner.ExpandedBinaryCertified a b (b+u) →
    ¬ Steiner.CatalogCertified K a b (b+u) → ¬ G a b (b+u) →
    GridSpan a b (b+u) (expected a b (b+u))

abbrev NearDesign24 (K : List ℕ) (G : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    ¬ FourFirstGap a b c → ¬ SpareCovered a b c → ¬ AxisCovered a b c →
    ¬ FractionCovered a b c → ¬ RationalCovered a b c → ¬ PivotCovered a b c →
    ¬ TwinCovered a b c → ¬ UniformCovered a b c → ¬ EvenTwinCovered a b c →
    ¬ InitialFourCovered a b c → ¬ NewCover a b c → ¬ Wide.Certified a b c →
    ¬ Wide.OddCertified a b c → ¬ Tri.Certified a b c → ¬ Steiner.ExpandedBinaryCertified a b c → ¬ CoversThirdGap a b c →
    ¬ Steiner.CatalogCertified K a b c → ¬ G a b c → GridSpan a b c (expected a b c)

abbrev LongDesign24 (K : List ℕ) (G : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    ¬ SpareCovered a b c → ¬ AxisCovered a b c → ¬ Packet.Rotor.Frozen a b c →
    ¬ FractionCovered a b c → ¬ Packet.Triple.TotalKeys a b c →
    ¬ RationalCovered a b c → ¬ MidWave16.Covered a b c →
    ¬ PivotCovered a b c → ¬ MidWave16.Additional a b c →
    ¬ UniformCovered a b c → ¬ Packet.Mono.KeysAB a b c → ¬ Packet.Flex.Keys a b c →
    ¬ NewCover a b c → ¬ NewMiddle a b c → ¬ Wide.Certified a b c →
    ¬ Wide.OddCertified a b c → ¬ Tri.Certified a b c → ¬ Steiner.ExpandedBinaryCertified a b c → ¬ CoversThirdGap a b c →
    ¬ Steiner.CatalogCertified K a b c → ¬ G a b c → GridSpan a b c (expected a b c)


/-- Keep all old hypotheses and remove only the points with a verified
new GridSpan witness at exactly the expected rank. -/
theorem narrow_design_iff {K : List ℕ} {G : ℕ → ℕ → ℕ → Prop}
    (sound : ∀ a b c, G a b c → GridSpan a b c (expected a b c)) (n : ℕ) :
    NarrowCatalog23 K n ↔ NarrowDesign24 K G n := by
  constructor
  · intro h a b u hn ha hb hu hg he hc hz hp hodd htri hbin hcat _
    exact h a b u hn ha hb hu hg he hc hz hp hodd htri hbin hcat
  · intro h a b u hn ha hb hu hg he hc hz hp hodd htri hbin hcat
    by_cases hx : G a b (b+u)
    · exact sound a b (b+u) hx
    · exact h a b u hn ha hb hu hg he hc hz hp hodd htri hbin hcat hx

theorem near_design_iff {K : List ℕ} {G : ℕ → ℕ → ℕ → Prop}
    (sound : ∀ a b c, G a b c → GridSpan a b c (expected a b c)) :
    NearCatalog23 K ↔ NearDesign24 K G := by
  constructor
  · intro h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hodd htri hbin hgap hcat _
    exact h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hodd htri hbin hgap hcat
  · intro h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hodd htri hbin hgap hcat
    by_cases hx : G a b c
    · exact sound a b c hx
    · exact h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hodd htri hbin hgap hcat hx

theorem long_design_iff {K : List ℕ} {G : ℕ → ℕ → ℕ → Prop}
    (sound : ∀ a b c, G a b c → GridSpan a b c (expected a b c)) :
    LongCatalog23 K ↔ LongDesign24 K G := by
  constructor
  · intro h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri hbin hgap hcat _
    exact h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri hbin hgap hcat
  · intro h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri hbin hgap hcat
    by_cases hx : G a b c
    · exact sound a b c hx
    · exact h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd htri hbin hgap hcat hx

theorem with_design24 {S : Prop} {K : List ℕ} {G : ℕ → ℕ → ℕ → Prop}
    (sound : ∀ a b c, G a b c → GridSpan a b c (expected a b c))
    (h : H3Exact ↔ (S ∧ NarrowCatalog23 K 12 ∧ NearCatalog23 K ∧ LongCatalog23 K)) :
    H3Exact ↔ (S ∧ NarrowDesign24 K G 12 ∧ NearDesign24 K G ∧ LongDesign24 K G) := by
  rw [h,narrow_design_iff sound,near_design_iff sound,long_design_iff sound]

theorem with_fano24 {S : Prop} {K : List ℕ}
    (h : H3Exact ↔ (S ∧ NarrowCatalog23 K 12 ∧ NearCatalog23 K ∧ LongCatalog23 K)) :
    H3Exact ↔ (S ∧ NarrowDesign24 K Steiner.FanoCertified 12 ∧ NearDesign24 K Steiner.FanoCertified ∧
      LongDesign24 K Steiner.FanoCertified) :=
  with_design24 (fun _ _ _ hc => Steiner.fano_certified_grid hc) h

theorem with_extended_fano24 {S : Prop}
    (h : H3Exact ↔ (S ∧ NarrowSteiner22 12 ∧ NearCombined22 ∧ LongCombined22)) :
    H3Exact ↔
      (S ∧ NarrowDesign24 Steiner.extendedCatalog Steiner.FanoCertified 12 ∧
        NearDesign24 Steiner.extendedCatalog Steiner.FanoCertified ∧
        LongDesign24 Steiner.extendedCatalog Steiner.FanoCertified) :=
  with_fano24 (with_catalog23 Steiner.extendedCatalog_sound h)

#print axioms with_extended_fano24
end RectangularH3.SubmissionWave24
