import Wave20Long
import PencilWideResidual

namespace RectangularH3.SubmissionWave20
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17 SubmissionWave18
open ShortPencil

abbrev NearAfterPencil20 : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    ¬ FourFirstGap a b c → ¬ SpareCovered a b c → ¬ AxisCovered a b c →
    ¬ FractionCovered a b c → ¬ RationalCovered a b c → ¬ PivotCovered a b c →
    ¬ TwinCovered a b c → ¬ UniformCovered a b c → ¬ EvenTwinCovered a b c →
    ¬ InitialFourCovered a b c → ¬ NewCover a b c →
    ¬ Wide.Certified a b c → GridSpan a b c (expected a b c)

abbrev LongAfterPencil20 : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    ¬ SpareCovered a b c → ¬ AxisCovered a b c → ¬ Packet.Rotor.Frozen a b c →
    ¬ FractionCovered a b c → ¬ Packet.Triple.TotalKeys a b c →
    ¬ RationalCovered a b c → ¬ MidWave16.Covered a b c →
    ¬ PivotCovered a b c → ¬ MidWave16.Additional a b c →
    ¬ UniformCovered a b c → ¬ Packet.Mono.KeysAB a b c → ¬ Packet.Flex.Keys a b c →
    ¬ NewCover a b c → ¬ NewMiddle a b c → ¬ Wide.Certified a b c →
    GridSpan a b c (expected a b c)

theorem near_pencil_twenty : SubmissionWave18.NearOpen ↔ NearAfterPencil20 := by
  constructor
  · intro h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn _
    exact h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn
  · intro h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn
    by_cases hx : Wide.Certified a b c
    · exact Wide.certified_grid hx
    · exact h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hx

theorem long_pencil_twenty : LongRemaining20 ↔ LongAfterPencil20 := by
  constructor
  · intro h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' _
    exact h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm'
  · intro h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm'
    by_cases hx : Wide.Certified a b c
    · exact Wide.certified_grid hx
    · exact h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hx

theorem official_target_iff_pencil20 {S : Prop} (hS : SmallShort ↔ S) :
    H3Exact ↔ (S ∧ Wide.NarrowRemaining 12 ∧ NearAfterPencil20 ∧ LongAfterPencil20) := by
  rw [exact_reduce_with_short hS, ShortPerfect.narrow_iff 12, Wide.narrow_iff 12,
    near_pencil_twenty, long_twenty_exact, long_pencil_twenty]

#print axioms near_pencil_twenty
#print axioms long_pencil_twenty
#print axioms official_target_iff_pencil20
end RectangularH3.SubmissionWave20
