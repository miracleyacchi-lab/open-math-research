import Wave22CombinedResidual

namespace RectangularH3.SubmissionWave26
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17
  SubmissionWave18 SubmissionWave19 SubmissionWave20 SubmissionWave21 SubmissionWave22
  ShortPencil ShortPlateau RectangularH3.OneSided.Many.Unary

abbrev NarrowMinimal26 (G : ℕ → ℕ → ℕ → Prop) (n : ℕ) : Prop :=
  ∀ a b u, n<a → 4≤a → a≤b → 0<u → u+2<a →
    (b≤a+1 ∨ ShortPerfect.excess a b u < slope a b u (expected a b (b+u))) →
    ¬ Boundary.Matching.Covers a b (b+u) → ¬ SubmissionWave14.SlicedZero a b (b+u) →
    ¬ Wide.Certified a b (b+u) → ¬ Wide.OddCertified a b (b+u) →
    ¬ G a b (b+u) → GridSpan a b (b+u) (expected a b (b+u))

abbrev NearMinimal26 (G : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    ¬ FourFirstGap a b c → ¬ SpareCovered a b c → ¬ AxisCovered a b c →
    ¬ FractionCovered a b c → ¬ RationalCovered a b c → ¬ PivotCovered a b c →
    ¬ TwinCovered a b c → ¬ UniformCovered a b c → ¬ EvenTwinCovered a b c →
    ¬ InitialFourCovered a b c → ¬ NewCover a b c → ¬ Wide.Certified a b c →
    ¬ Wide.OddCertified a b c → ¬ CoversThirdGap a b c →
    ¬ G a b c → GridSpan a b c (expected a b c)

abbrev LongMinimal26 (G : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    ¬ SpareCovered a b c → ¬ AxisCovered a b c → ¬ Packet.Rotor.Frozen a b c →
    ¬ FractionCovered a b c → ¬ Packet.Triple.TotalKeys a b c →
    ¬ RationalCovered a b c → ¬ MidWave16.Covered a b c →
    ¬ PivotCovered a b c → ¬ MidWave16.Additional a b c →
    ¬ UniformCovered a b c → ¬ Packet.Mono.KeysAB a b c → ¬ Packet.Flex.Keys a b c →
    ¬ NewCover a b c → ¬ NewMiddle a b c → ¬ Wide.Certified a b c →
    ¬ Wide.OddCertified a b c → ¬ CoversThirdGap a b c →
    ¬ G a b c → GridSpan a b c (expected a b c)

def Dominates26 (G : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ a b c, (Tri.Certified a b c ∨ Steiner.ExpandedBinaryCertified a b c) → G a b c

theorem narrow_minimal_iff {G : ℕ → ℕ → ℕ → Prop} (sound : ∀ a b c, G a b c → GridSpan a b c (expected a b c))
    (h : Dominates26 G) (n : ℕ) :
    NarrowSteiner22 n ↔ NarrowMinimal26 G n := by
  constructor
  · intro f a b u hn ha hb hu hg he hc hz hp hodd hx
    exact f a b u hn ha hb hu hg he hc hz hp hodd
      (fun ht => hx (h _ _ _ (.inl ht))) (fun hb => hx (h _ _ _ (.inr hb)))
  · intro f a b u hn ha hb hu hg he hc hz hp hodd _ _
    by_cases hx : G a b (b+u)
    · exact sound _ _ _ hx
    · exact f a b u hn ha hb hu hg he hc hz hp hodd hx

theorem near_minimal_iff {G : ℕ → ℕ → ℕ → Prop} (sound : ∀ a b c, G a b c → GridSpan a b c (expected a b c))
    (h : Dominates26 G) :
    NearCombined22 ↔ NearMinimal26 G := by
  constructor
  · intro f a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hodd hgap hx
    exact f a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hodd
      (fun ht => hx (h _ _ _ (.inl ht))) (fun hb => hx (h _ _ _ (.inr hb))) hgap
  · intro f a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hodd _ _ hgap
    by_cases hx : G a b c
    · exact sound _ _ _ hx
    · exact f a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hodd hgap hx

theorem long_minimal_iff {G : ℕ → ℕ → ℕ → Prop} (sound : ∀ a b c, G a b c → GridSpan a b c (expected a b c))
    (h : Dominates26 G) :
    LongCombined22 ↔ LongMinimal26 G := by
  constructor
  · intro f a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd hgap hx
    exact f a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd
      (fun ht => hx (h _ _ _ (.inl ht))) (fun hb => hx (h _ _ _ (.inr hb))) hgap
  · intro f a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd _ _ hgap
    by_cases hx : G a b c
    · exact sound _ _ _ hx
    · exact f a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hodd hgap hx

theorem with_minimal26 {S : Prop} {G : ℕ → ℕ → ℕ → Prop}
    (sound : ∀ a b c, G a b c → GridSpan a b c (expected a b c)) (d : Dominates26 G)
    (h : H3Exact ↔ (S ∧ NarrowSteiner22 12 ∧ NearCombined22 ∧ LongCombined22)) :
    H3Exact ↔ (S ∧ NarrowMinimal26 G 12 ∧ NearMinimal26 G ∧ LongMinimal26 G) := by
  rw [h,narrow_minimal_iff sound d,near_minimal_iff sound d,long_minimal_iff sound d]

#print axioms with_minimal26
end RectangularH3.SubmissionWave26
