import ElevenReindex
import ElevenColumnCoverage
import ElevenInverseChecks

namespace RectangularH3.ElevenCore

def pick0 (j : Fin 40) : Row 1 3 1 3 :=
  ((rowOrder 1 3 1 3).toArray[
    (selectedRows0.toArray[j.val]!)]?).getD (.inl (0,0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt0_injective : Function.Injective columnAt0 := by
  change ∀ x y : Fin 40, columnAt0 x = columnAt0 y → x = y
  decide +kernel

noncomputable def columnEquiv0 : Fin 40 ≃ Unknown 1 3 1 :=
  Equiv.ofBijective columnAt0 ⟨columnAt0_injective, columnAt0_surjective⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minor_match0 : actualMinor0 =
    (fun a b => literalMatrix 1 3 1 3 false (pick0 a) (columnAt0 b)) := by
  decide +kernel

theorem orderedRank0 : OrderedFullRank 1 3 1 3 false := by
  apply ordered_full_rank_of_reindexed_minor 1 3 1 3 40 false
    selectedRows0 inverse0 actual_inverse0 columnEquiv0 pick0
  exact minor_match0

#print axioms orderedRank0

def pick1 (j : Fin 40) : Row 1 3 1 3 :=
  ((rowOrder 1 3 1 3).toArray[
    (selectedRows1.toArray[j.val]!)]?).getD (.inl (0,0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt1_injective : Function.Injective columnAt1 := by
  change ∀ x y : Fin 40, columnAt1 x = columnAt1 y → x = y
  decide +kernel

noncomputable def columnEquiv1 : Fin 40 ≃ Unknown 1 3 1 :=
  Equiv.ofBijective columnAt1 ⟨columnAt1_injective, columnAt1_surjective⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minor_match1 : actualMinor1 =
    (fun a b => literalMatrix 1 3 1 3 true (pick1 a) (columnAt1 b)) := by
  decide +kernel

theorem orderedRank1 : OrderedFullRank 1 3 1 3 true := by
  apply ordered_full_rank_of_reindexed_minor 1 3 1 3 40 true
    selectedRows1 inverse1 actual_inverse1 columnEquiv1 pick1
  exact minor_match1

#print axioms orderedRank1

def pick2 (j : Fin 120) : Row 1 3 3 10 :=
  ((rowOrder 1 3 3 10).toArray[
    (selectedRows2.toArray[j.val]!)]?).getD (.inl (0,0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt2_injective : Function.Injective columnAt2 := by
  change ∀ x y : Fin 120, columnAt2 x = columnAt2 y → x = y
  decide +kernel

noncomputable def columnEquiv2 : Fin 120 ≃ Unknown 1 3 3 :=
  Equiv.ofBijective columnAt2 ⟨columnAt2_injective, columnAt2_surjective⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minor_match2 : actualMinor2 =
    (fun a b => literalMatrix 1 3 3 10 false (pick2 a) (columnAt2 b)) := by
  decide +kernel

theorem orderedRank2 : OrderedFullRank 1 3 3 10 false := by
  apply ordered_full_rank_of_reindexed_minor 1 3 3 10 120 false
    selectedRows2 inverse2 actual_inverse2 columnEquiv2 pick2
  exact minor_match2

#print axioms orderedRank2

def pick3 (j : Fin 112) : Row 3 10 1 3 :=
  ((rowOrder 3 10 1 3).toArray[
    (selectedRows3.toArray[j.val]!)]?).getD (.inl (0,0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt3_injective : Function.Injective columnAt3 := by
  change ∀ x y : Fin 112, columnAt3 x = columnAt3 y → x = y
  decide +kernel

noncomputable def columnEquiv3 : Fin 112 ≃ Unknown 3 10 1 :=
  Equiv.ofBijective columnAt3 ⟨columnAt3_injective, columnAt3_surjective⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minor_match3 : actualMinor3 =
    (fun a b => literalMatrix 3 10 1 3 false (pick3 a) (columnAt3 b)) := by
  decide +kernel

theorem orderedRank3 : OrderedFullRank 3 10 1 3 false := by
  apply ordered_full_rank_of_reindexed_minor 3 10 1 3 112 false
    selectedRows3 inverse3 actual_inverse3 columnEquiv3 pick3
  exact minor_match3

#print axioms orderedRank3

def pick4 (j : Fin 336) : Row 3 10 3 10 :=
  ((rowOrder 3 10 3 10).toArray[
    (selectedRows4.toArray[j.val]!)]?).getD (.inl (0,0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt4_injective : Function.Injective columnAt4 := by
  change ∀ x y : Fin 336, columnAt4 x = columnAt4 y → x = y
  decide +kernel

noncomputable def columnEquiv4 : Fin 336 ≃ Unknown 3 10 3 :=
  Equiv.ofBijective columnAt4 ⟨columnAt4_injective, columnAt4_surjective⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minor_match4 : actualMinor4 =
    (fun a b => literalMatrix 3 10 3 10 false (pick4 a) (columnAt4 b)) := by
  decide +kernel

theorem orderedRank4 : OrderedFullRank 3 10 3 10 false := by
  apply ordered_full_rank_of_reindexed_minor 3 10 3 10 336 false
    selectedRows4 inverse4 actual_inverse4 columnEquiv4 pick4
  exact minor_match4

#print axioms orderedRank4

def pick5 (j : Fin 336) : Row 3 10 3 10 :=
  ((rowOrder 3 10 3 10).toArray[
    (selectedRows5.toArray[j.val]!)]?).getD (.inl (0,0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt5_injective : Function.Injective columnAt5 := by
  change ∀ x y : Fin 336, columnAt5 x = columnAt5 y → x = y
  decide +kernel

noncomputable def columnEquiv5 : Fin 336 ≃ Unknown 3 10 3 :=
  Equiv.ofBijective columnAt5 ⟨columnAt5_injective, columnAt5_surjective⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minor_match5 : actualMinor5 =
    (fun a b => literalMatrix 3 10 3 10 true (pick5 a) (columnAt5 b)) := by
  decide +kernel

theorem orderedRank5 : OrderedFullRank 3 10 3 10 true := by
  apply ordered_full_rank_of_reindexed_minor 3 10 3 10 336 true
    selectedRows5 inverse5 actual_inverse5 columnEquiv5 pick5
  exact minor_match5

#print axioms orderedRank5

def pick6 (j : Fin 224) : Row 3 10 2 7 :=
  ((rowOrder 3 10 2 7).toArray[
    (selectedRows6.toArray[j.val]!)]?).getD (.inl (0,0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt6_injective : Function.Injective columnAt6 := by
  change ∀ x y : Fin 224, columnAt6 x = columnAt6 y → x = y
  decide +kernel

noncomputable def columnEquiv6 : Fin 224 ≃ Unknown 3 10 2 :=
  Equiv.ofBijective columnAt6 ⟨columnAt6_injective, columnAt6_surjective⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minor_match6 : actualMinor6 =
    (fun a b => literalMatrix 3 10 2 7 false (pick6 a) (columnAt6 b)) := by
  decide +kernel

theorem orderedRank6 : OrderedFullRank 3 10 2 7 false := by
  apply ordered_full_rank_of_reindexed_minor 3 10 2 7 224 false
    selectedRows6 inverse6 actual_inverse6 columnEquiv6 pick6
  exact minor_match6

#print axioms orderedRank6

def pick7 (j : Fin 216) : Row 2 7 3 10 :=
  ((rowOrder 2 7 3 10).toArray[
    (selectedRows7.toArray[j.val]!)]?).getD (.inl (0,0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt7_injective : Function.Injective columnAt7 := by
  change ∀ x y : Fin 216, columnAt7 x = columnAt7 y → x = y
  decide +kernel

noncomputable def columnEquiv7 : Fin 216 ≃ Unknown 2 7 3 :=
  Equiv.ofBijective columnAt7 ⟨columnAt7_injective, columnAt7_surjective⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minor_match7 : actualMinor7 =
    (fun a b => literalMatrix 2 7 3 10 false (pick7 a) (columnAt7 b)) := by
  decide +kernel

theorem orderedRank7 : OrderedFullRank 2 7 3 10 false := by
  apply ordered_full_rank_of_reindexed_minor 2 7 3 10 216 false
    selectedRows7 inverse7 actual_inverse7 columnEquiv7 pick7
  exact minor_match7

#print axioms orderedRank7

def pick8 (j : Fin 144) : Row 2 7 2 7 :=
  ((rowOrder 2 7 2 7).toArray[
    (selectedRows8.toArray[j.val]!)]?).getD (.inl (0,0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt8_injective : Function.Injective columnAt8 := by
  change ∀ x y : Fin 144, columnAt8 x = columnAt8 y → x = y
  decide +kernel

noncomputable def columnEquiv8 : Fin 144 ≃ Unknown 2 7 2 :=
  Equiv.ofBijective columnAt8 ⟨columnAt8_injective, columnAt8_surjective⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minor_match8 : actualMinor8 =
    (fun a b => literalMatrix 2 7 2 7 false (pick8 a) (columnAt8 b)) := by
  decide +kernel

theorem orderedRank8 : OrderedFullRank 2 7 2 7 false := by
  apply ordered_full_rank_of_reindexed_minor 2 7 2 7 144 false
    selectedRows8 inverse8 actual_inverse8 columnEquiv8 pick8
  exact minor_match8

#print axioms orderedRank8

def pick9 (j : Fin 144) : Row 2 7 2 7 :=
  ((rowOrder 2 7 2 7).toArray[
    (selectedRows9.toArray[j.val]!)]?).getD (.inl (0,0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt9_injective : Function.Injective columnAt9 := by
  change ∀ x y : Fin 144, columnAt9 x = columnAt9 y → x = y
  decide +kernel

noncomputable def columnEquiv9 : Fin 144 ≃ Unknown 2 7 2 :=
  Equiv.ofBijective columnAt9 ⟨columnAt9_injective, columnAt9_surjective⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minor_match9 : actualMinor9 =
    (fun a b => literalMatrix 2 7 2 7 true (pick9 a) (columnAt9 b)) := by
  decide +kernel

theorem orderedRank9 : OrderedFullRank 2 7 2 7 true := by
  apply ordered_full_rank_of_reindexed_minor 2 7 2 7 144 true
    selectedRows9 inverse9 actual_inverse9 columnEquiv9 pick9
  exact minor_match9

#print axioms orderedRank9

def pick10 (j : Fin 216) : Row 2 7 3 11 :=
  ((rowOrder 2 7 3 11).toArray[
    (selectedRows10.toArray[j.val]!)]?).getD (.inl (0,0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt10_injective : Function.Injective columnAt10 := by
  change ∀ x y : Fin 216, columnAt10 x = columnAt10 y → x = y
  decide +kernel

noncomputable def columnEquiv10 : Fin 216 ≃ Unknown 2 7 3 :=
  Equiv.ofBijective columnAt10 ⟨columnAt10_injective, columnAt10_surjective⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minor_match10 : actualMinor10 =
    (fun a b => literalMatrix 2 7 3 11 false (pick10 a) (columnAt10 b)) := by
  decide +kernel

theorem orderedRank10 : OrderedFullRank 2 7 3 11 false := by
  apply ordered_full_rank_of_reindexed_minor 2 7 3 11 216 false
    selectedRows10 inverse10 actual_inverse10 columnEquiv10 pick10
  exact minor_match10

#print axioms orderedRank10

def pick11 (j : Fin 208) : Row 3 11 2 7 :=
  ((rowOrder 3 11 2 7).toArray[
    (selectedRows11.toArray[j.val]!)]?).getD (.inl (0,0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt11_injective : Function.Injective columnAt11 := by
  change ∀ x y : Fin 208, columnAt11 x = columnAt11 y → x = y
  decide +kernel

noncomputable def columnEquiv11 : Fin 208 ≃ Unknown 3 11 2 :=
  Equiv.ofBijective columnAt11 ⟨columnAt11_injective, columnAt11_surjective⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minor_match11 : actualMinor11 =
    (fun a b => literalMatrix 3 11 2 7 false (pick11 a) (columnAt11 b)) := by
  decide +kernel

theorem orderedRank11 : OrderedFullRank 3 11 2 7 false := by
  apply ordered_full_rank_of_reindexed_minor 3 11 2 7 208 false
    selectedRows11 inverse11 actual_inverse11 columnEquiv11 pick11
  exact minor_match11

#print axioms orderedRank11

def pick12 (j : Fin 312) : Row 3 11 3 11 :=
  ((rowOrder 3 11 3 11).toArray[
    (selectedRows12.toArray[j.val]!)]?).getD (.inl (0,0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt12_injective : Function.Injective columnAt12 := by
  change ∀ x y : Fin 312, columnAt12 x = columnAt12 y → x = y
  decide +kernel

noncomputable def columnEquiv12 : Fin 312 ≃ Unknown 3 11 3 :=
  Equiv.ofBijective columnAt12 ⟨columnAt12_injective, columnAt12_surjective⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minor_match12 : actualMinor12 =
    (fun a b => literalMatrix 3 11 3 11 false (pick12 a) (columnAt12 b)) := by
  decide +kernel

theorem orderedRank12 : OrderedFullRank 3 11 3 11 false := by
  apply ordered_full_rank_of_reindexed_minor 3 11 3 11 312 false
    selectedRows12 inverse12 actual_inverse12 columnEquiv12 pick12
  exact minor_match12

#print axioms orderedRank12

def pick13 (j : Fin 312) : Row 3 11 3 11 :=
  ((rowOrder 3 11 3 11).toArray[
    (selectedRows13.toArray[j.val]!)]?).getD (.inl (0,0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt13_injective : Function.Injective columnAt13 := by
  change ∀ x y : Fin 312, columnAt13 x = columnAt13 y → x = y
  decide +kernel

noncomputable def columnEquiv13 : Fin 312 ≃ Unknown 3 11 3 :=
  Equiv.ofBijective columnAt13 ⟨columnAt13_injective, columnAt13_surjective⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minor_match13 : actualMinor13 =
    (fun a b => literalMatrix 3 11 3 11 true (pick13 a) (columnAt13 b)) := by
  decide +kernel

theorem orderedRank13 : OrderedFullRank 3 11 3 11 true := by
  apply ordered_full_rank_of_reindexed_minor 3 11 3 11 312 true
    selectedRows13 inverse13 actual_inverse13 columnEquiv13 pick13
  exact minor_match13

#print axioms orderedRank13

def pick14 (j : Fin 104) : Row 3 11 1 4 :=
  ((rowOrder 3 11 1 4).toArray[
    (selectedRows14.toArray[j.val]!)]?).getD (.inl (0,0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt14_injective : Function.Injective columnAt14 := by
  change ∀ x y : Fin 104, columnAt14 x = columnAt14 y → x = y
  decide +kernel

noncomputable def columnEquiv14 : Fin 104 ≃ Unknown 3 11 1 :=
  Equiv.ofBijective columnAt14 ⟨columnAt14_injective, columnAt14_surjective⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minor_match14 : actualMinor14 =
    (fun a b => literalMatrix 3 11 1 4 false (pick14 a) (columnAt14 b)) := by
  decide +kernel

theorem orderedRank14 : OrderedFullRank 3 11 1 4 false := by
  apply ordered_full_rank_of_reindexed_minor 3 11 1 4 104 false
    selectedRows14 inverse14 actual_inverse14 columnEquiv14 pick14
  exact minor_match14

#print axioms orderedRank14

def pick15 (j : Fin 96) : Row 1 4 3 11 :=
  ((rowOrder 1 4 3 11).toArray[
    (selectedRows15.toArray[j.val]!)]?).getD (.inl (0,0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt15_injective : Function.Injective columnAt15 := by
  change ∀ x y : Fin 96, columnAt15 x = columnAt15 y → x = y
  decide +kernel

noncomputable def columnEquiv15 : Fin 96 ≃ Unknown 1 4 3 :=
  Equiv.ofBijective columnAt15 ⟨columnAt15_injective, columnAt15_surjective⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minor_match15 : actualMinor15 =
    (fun a b => literalMatrix 1 4 3 11 false (pick15 a) (columnAt15 b)) := by
  decide +kernel

theorem orderedRank15 : OrderedFullRank 1 4 3 11 false := by
  apply ordered_full_rank_of_reindexed_minor 1 4 3 11 96 false
    selectedRows15 inverse15 actual_inverse15 columnEquiv15 pick15
  exact minor_match15

#print axioms orderedRank15

def pick16 (j : Fin 32) : Row 1 4 1 4 :=
  ((rowOrder 1 4 1 4).toArray[
    (selectedRows16.toArray[j.val]!)]?).getD (.inl (0,0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt16_injective : Function.Injective columnAt16 := by
  change ∀ x y : Fin 32, columnAt16 x = columnAt16 y → x = y
  decide +kernel

noncomputable def columnEquiv16 : Fin 32 ≃ Unknown 1 4 1 :=
  Equiv.ofBijective columnAt16 ⟨columnAt16_injective, columnAt16_surjective⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minor_match16 : actualMinor16 =
    (fun a b => literalMatrix 1 4 1 4 false (pick16 a) (columnAt16 b)) := by
  decide +kernel

theorem orderedRank16 : OrderedFullRank 1 4 1 4 false := by
  apply ordered_full_rank_of_reindexed_minor 1 4 1 4 32 false
    selectedRows16 inverse16 actual_inverse16 columnEquiv16 pick16
  exact minor_match16

#print axioms orderedRank16

def pick17 (j : Fin 32) : Row 1 4 1 4 :=
  ((rowOrder 1 4 1 4).toArray[
    (selectedRows17.toArray[j.val]!)]?).getD (.inl (0,0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt17_injective : Function.Injective columnAt17 := by
  change ∀ x y : Fin 32, columnAt17 x = columnAt17 y → x = y
  decide +kernel

noncomputable def columnEquiv17 : Fin 32 ≃ Unknown 1 4 1 :=
  Equiv.ofBijective columnAt17 ⟨columnAt17_injective, columnAt17_surjective⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minor_match17 : actualMinor17 =
    (fun a b => literalMatrix 1 4 1 4 true (pick17 a) (columnAt17 b)) := by
  decide +kernel

theorem orderedRank17 : OrderedFullRank 1 4 1 4 true := by
  apply ordered_full_rank_of_reindexed_minor 1 4 1 4 32 true
    selectedRows17 inverse17 actual_inverse17 columnEquiv17 pick17
  exact minor_match17

#print axioms orderedRank17

end RectangularH3.ElevenCore
