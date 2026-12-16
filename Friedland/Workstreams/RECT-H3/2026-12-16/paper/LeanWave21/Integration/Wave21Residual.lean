import Wave20NoEight
import OddTailGate21

namespace RectangularH3.SubmissionWave21
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17 SubmissionWave18
  SubmissionWave19 SubmissionWave20 ShortPencil ShortPlateau

def oddRemaining (a : ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  l.filter (fun j => decide (¬ Wide.OddCertified a j.1 (j.1+j.2)))

theorem odd_seed_iff (a : ℕ) (l : List (ℕ × ℕ)) :
    SeedList a l ↔ SeedList a (oddRemaining a l) := by
  constructor
  · intro h b u hm
    exact h b u (List.mem_filter.mp hm).1
  · intro h b u hm
    by_cases hp : Wide.OddCertified a b (b+u)
    · exact Wide.odd_certified_grid hp
    · exact h b u (List.mem_filter.mpr ⟨hm,decide_eq_true hp⟩)

structure SmallOdd21 : Prop where
  s39 : ShortSeed39
  s70 : ShortSeed70
  s9 : SeedList 9 (oddRemaining 9 (Wide.remaining 9 remaining9))
  s10 : SeedList 10 (oddRemaining 10 (Wide.remaining 10 remaining10))
  s11 : SeedList 11 (oddRemaining 11 ShortBands.remaining_11_11_19)
  s12 : SeedList 12 (oddRemaining 12 (Wide.remaining 12 residual12))

theorem small_odd_iff : SmallNoEight20 ↔ SmallOdd21 := by
  constructor
  · intro h
    exact ⟨h.s39,h.s70,(odd_seed_iff _ _).mp h.s9,(odd_seed_iff _ _).mp h.s10,
      (odd_seed_iff _ _).mp h.s11,(odd_seed_iff _ _).mp h.s12⟩
  · intro h
    exact ⟨h.s39,h.s70,(odd_seed_iff _ _).mpr h.s9,(odd_seed_iff _ _).mpr h.s10,
      (odd_seed_iff _ _).mpr h.s11,(odd_seed_iff _ _).mpr h.s12⟩

abbrev NarrowOdd21 (n : ℕ) : Prop :=
  ∀ a b u, n<a → 4≤a → a≤b → 0<u → u+2<a →
    (b≤a+1 ∨ ShortPerfect.excess a b u < slope a b u (expected a b (b+u))) →
    ¬ Boundary.Matching.Covers a b (b+u) → ¬ SubmissionWave14.SlicedZero a b (b+u) →
    ¬ Wide.Certified a b (b+u) → ¬ Wide.OddCertified a b (b+u) →
    GridSpan a b (b+u) (expected a b (b+u))

theorem narrow_odd_iff (n : ℕ) : Wide.NarrowRemaining n ↔ NarrowOdd21 n := by
  constructor
  · intro h a b u hn ha hb hu hg he hc hz hp _
    exact h a b u hn ha hb hu hg he hc hz hp
  · intro h a b u hn ha hb hu hg he hc hz hp
    by_cases hodd : Wide.OddCertified a b (b+u)
    · exact Wide.odd_certified_grid hodd
    · exact h a b u hn ha hb hu hg he hc hz hp hodd

abbrev NearOdd21 : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    ¬ FourFirstGap a b c → ¬ SpareCovered a b c → ¬ AxisCovered a b c →
    ¬ FractionCovered a b c → ¬ RationalCovered a b c → ¬ PivotCovered a b c →
    ¬ TwinCovered a b c → ¬ UniformCovered a b c → ¬ EvenTwinCovered a b c →
    ¬ InitialFourCovered a b c → ¬ NewCover a b c → ¬ Wide.Certified a b c →
    ¬ Wide.OddCertified a b c → GridSpan a b c (expected a b c)

abbrev LongOdd21 : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    ¬ SpareCovered a b c → ¬ AxisCovered a b c → ¬ Packet.Rotor.Frozen a b c →
    ¬ FractionCovered a b c → ¬ Packet.Triple.TotalKeys a b c →
    ¬ RationalCovered a b c → ¬ MidWave16.Covered a b c →
    ¬ PivotCovered a b c → ¬ MidWave16.Additional a b c →
    ¬ UniformCovered a b c → ¬ Packet.Mono.KeysAB a b c → ¬ Packet.Flex.Keys a b c →
    ¬ NewCover a b c → ¬ NewMiddle a b c → ¬ Wide.Certified a b c →
    ¬ Wide.OddCertified a b c → GridSpan a b c (expected a b c)

theorem near_odd_iff : NearAfterPencil20 ↔ NearOdd21 := by
  constructor
  · intro h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw _
    exact h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw
  · intro h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw
    by_cases hx : Wide.OddCertified a b c
    · exact Wide.odd_certified_grid hx
    · exact h a b c hs hr hL hU h4 hS hA hF hR hp ht hu he hi hn hw hx

theorem long_odd_iff : LongAfterPencil20 ↔ LongOdd21 := by
  constructor
  · intro h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw _
    exact h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw
  · intro h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw
    by_cases hx : Wide.OddCertified a b c
    · exact Wide.odd_certified_grid hx
    · exact h a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hm hflex hn hm' hw hx

theorem official_target_iff_odd21 :
    H3Exact ↔ (SmallOdd21 ∧ NarrowOdd21 12 ∧ NearOdd21 ∧ LongOdd21) := by
  rw [official_target_iff_no_eight20,small_odd_iff,narrow_odd_iff 12,near_odd_iff,long_odd_iff]

#print axioms odd_seed_iff
#print axioms official_target_iff_odd21
end RectangularH3.SubmissionWave21
