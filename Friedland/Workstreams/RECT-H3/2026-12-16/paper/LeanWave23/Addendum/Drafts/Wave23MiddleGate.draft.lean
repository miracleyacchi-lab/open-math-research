import Wave23SmallExact
import Wave23CatalogResidual
import SteinerThirteenGate23
import MidAllMaskClipResidual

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

abbrev middleCases22 :=
  Packet.AllMask.selected22 ++ Packet.AllMaskClip.selectedClip22

def CoversMiddle22 (a b c : ℕ) : Prop := (a,b,c)∈middleCases22

theorem middle22_grid {a b c : ℕ} (h : CoversMiddle22 a b c) :
    GridSpan a b c (expected a b c) := by
  rcases List.mem_append.mp h with h|h
  · exact Packet.AllMask.selected_grid22 a b c h
  · exact Packet.AllMaskClip.selected_grid_clip22 a b c h

theorem middle22_count : middleCases22.length = 21 ∧ middleCases22.Nodup := by
  decide +kernel

theorem middle22_long : middleCases22.all (fun p => decide (L p.1 p.2.1+5≤p.2.2)) = true := by
  decide +kernel

theorem official_target_iff_midsmall23 :
    H3Exact ↔ (SmallRefined23 ∧ NarrowSteiner22 12 ∧ NearCombined22 ∧
      LongFiltered23 CoversMiddle22) :=
  with_long_filter23 official_target_iff_small23 (fun _ _ _ _ h => middle22_grid h)

theorem official_target_iff_thirteen_mid23 :
    H3Exact ↔ (SmallRefined23 ∧ NarrowCatalog23 Steiner.thirteenCatalog 12 ∧ NearCatalog23 Steiner.thirteenCatalog ∧
      LongCatalogFiltered23 Steiner.thirteenCatalog CoversMiddle22) :=
  with_catalog_longfilter23 (with_catalog23 Steiner.thirteenCatalog_sound official_target_iff_small23)
    (fun _ _ _ _ h => middle22_grid h)

#print axioms official_target_iff_thirteen_mid23
#print axioms middle22_count
#print axioms middle22_long
#print axioms official_target_iff_midsmall23

end RectangularH3.SubmissionWave23
