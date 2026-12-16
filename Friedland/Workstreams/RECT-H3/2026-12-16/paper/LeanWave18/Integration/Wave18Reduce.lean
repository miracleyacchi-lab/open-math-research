import Wave18Gates

namespace RectangularH3.SubmissionWave18
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17

abbrev NearOpen : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    ¬ FourFirstGap a b c → ¬ SpareCovered a b c → ¬ AxisCovered a b c →
    ¬ FractionCovered a b c → ¬ RationalCovered a b c → ¬ PivotCovered a b c →
    ¬ TwinCovered a b c → ¬ UniformCovered a b c → ¬ EvenTwinCovered a b c →
    ¬ InitialFourCovered a b c → ¬ NewCover a b c → GridSpan a b c (expected a b c)

abbrev LongOpen : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    ¬ SpareCovered a b c → ¬ AxisCovered a b c → ¬ Packet.Rotor.Frozen a b c →
    ¬ FractionCovered a b c → ¬ Packet.Triple.TotalKeys a b c →
    ¬ RationalCovered a b c → ¬ MidWave16.Covered a b c →
    ¬ PivotCovered a b c → ¬ MidWave16.Additional a b c →
    ¬ UniformCovered a b c → ¬ Packet.Mono.KeysAB a b c → ¬ Packet.Flex.Keys a b c →
    ¬ NewCover a b c → GridSpan a b c (expected a b c)

theorem exact_reduce_with_short {S : Prop} (hk : SmallShort ↔ S) :
    H3Exact ↔ (S ∧ SubmissionWave10.ShortSeedsAbove 12 ∧ NearOpen ∧ LongOpen) := by
  constructor
  · intro h
    have H := exact_iff_wide_final.mp h
    exact ⟨hk.mp H.small,H.above12,
      fun a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi _ =>
        H.near a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi,
      fun a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex _ =>
        H.long a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex⟩
  · rintro ⟨h,s,hn,hl⟩
    apply exact_iff_wide_final.mpr
    refine ⟨hk.mpr h,s,?_,?_⟩
    · intro a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi
      by_cases hnew : NewCover a b c
      · exact new_grid hs hnew
      · exact hn a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hnew
    · intro a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex
      by_cases hnew : NewCover a b c
      · exact new_grid hs hnew
      · exact hl a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hnew

#print axioms exact_reduce_with_short
end RectangularH3.SubmissionWave18
