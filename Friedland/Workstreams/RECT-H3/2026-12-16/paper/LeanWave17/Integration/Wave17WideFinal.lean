import Wave17CoreAtlas
import MidFlexCoverage
import A4MixedCover

namespace RectangularH3.SubmissionWave17
open SubmissionWave14 SubmissionWave15 SubmissionWave16

def InitialFourCovered (a b c : ℕ) : Prop := a=4 ∧ c≤b+4

theorem initial_four_grid {a b c : ℕ} (h : Strict a b c) (ht : InitialFourCovered a b c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨rfl,hh⟩ := ht
  exact four_initial h hh

abbrev NearAfterInitial : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    ¬ FourFirstGap a b c → ¬ SpareCovered a b c → ¬ AxisCovered a b c →
    ¬ FractionCovered a b c → ¬ RationalCovered a b c → ¬ PivotCovered a b c →
    ¬ TwinCovered a b c → ¬ UniformCovered a b c → ¬ EvenTwinCovered a b c →
    ¬ InitialFourCovered a b c → GridSpan a b c (expected a b c)

abbrev LongFinal17 : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    ¬ SpareCovered a b c → ¬ AxisCovered a b c → ¬ Packet.Rotor.Frozen a b c →
    ¬ FractionCovered a b c → ¬ Packet.Triple.TotalKeys a b c →
    ¬ RationalCovered a b c → ¬ MidWave16.Covered a b c →
    ¬ PivotCovered a b c → ¬ MidWave16.Additional a b c →
    ¬ UniformCovered a b c → ¬ Packet.Mono.KeysAB a b c → ¬ Packet.Flex.Keys a b c →
    GridSpan a b c (expected a b c)

structure WideResidual17 : Prop where
  small : SmallShort
  above12 : SubmissionWave10.ShortSeedsAbove 12
  near : NearAfterInitial
  long : LongFinal17

theorem exact_iff_wide_final : H3Exact ↔ WideResidual17 := by
  constructor
  · intro h
    have H := exact_iff_core_atlas.mp h
    exact ⟨H.small,H.above12,
      fun a b c hs hr hL hU h4 hS hA hF hR hp ht hu he _ =>
        H.near a b c hs hr hL hU h4 hS hA hF hR hp ht hu he,
      fun a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm _ =>
        H.long a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm⟩
  · intro h
    apply exact_iff_core_atlas.mpr
    refine ⟨h.small,h.above12,?_,?_⟩
    · intro a b c hs hr hL hU h4 hS hA hF hR hp ht hu he
      by_cases hk : InitialFourCovered a b c
      · exact initial_four_grid hs hk
      · exact h.near a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hk
    · intro a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm
      by_cases hk : Packet.Flex.Keys a b c
      · exact Packet.Flex.grid_keys hs hk
      · exact h.long a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hk

#print axioms initial_four_grid
#print axioms exact_iff_wide_final
end RectangularH3.SubmissionWave17
