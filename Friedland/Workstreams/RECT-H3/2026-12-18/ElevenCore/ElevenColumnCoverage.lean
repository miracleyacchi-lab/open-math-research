import ElevenConcreteMinors

namespace RectangularH3.ElevenCore

def columnAt (n h m N : ℕ) (fallback : Unknown n h m)
    (i : Fin N) : Unknown n h m :=
  ((columnOrder n h m).toArray[i.val]?).getD fallback

def columnAt0 : Fin 40 → Unknown 1 3 1 :=
  columnAt 1 3 1 40 (0,0,0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt0_surjective : Function.Surjective columnAt0 := by
  change ∀ p : Unknown 1 3 1, ∃ i : Fin 40, columnAt0 i = p
  decide +kernel

def columnAt1 : Fin 40 → Unknown 1 3 1 :=
  columnAt 1 3 1 40 (0,0,0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt1_surjective : Function.Surjective columnAt1 := by
  change ∀ p : Unknown 1 3 1, ∃ i : Fin 40, columnAt1 i = p
  decide +kernel

def columnAt2 : Fin 120 → Unknown 1 3 3 :=
  columnAt 1 3 3 120 (0,0,0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt2_surjective : Function.Surjective columnAt2 := by
  change ∀ p : Unknown 1 3 3, ∃ i : Fin 120, columnAt2 i = p
  decide +kernel

def columnAt3 : Fin 112 → Unknown 3 10 1 :=
  columnAt 3 10 1 112 (0,0,0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt3_surjective : Function.Surjective columnAt3 := by
  change ∀ p : Unknown 3 10 1, ∃ i : Fin 112, columnAt3 i = p
  decide +kernel

def columnAt4 : Fin 336 → Unknown 3 10 3 :=
  columnAt 3 10 3 336 (0,0,0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt4_surjective : Function.Surjective columnAt4 := by
  change ∀ p : Unknown 3 10 3, ∃ i : Fin 336, columnAt4 i = p
  decide +kernel

def columnAt5 : Fin 336 → Unknown 3 10 3 :=
  columnAt 3 10 3 336 (0,0,0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt5_surjective : Function.Surjective columnAt5 := by
  change ∀ p : Unknown 3 10 3, ∃ i : Fin 336, columnAt5 i = p
  decide +kernel

def columnAt6 : Fin 224 → Unknown 3 10 2 :=
  columnAt 3 10 2 224 (0,0,0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt6_surjective : Function.Surjective columnAt6 := by
  change ∀ p : Unknown 3 10 2, ∃ i : Fin 224, columnAt6 i = p
  decide +kernel

def columnAt7 : Fin 216 → Unknown 2 7 3 :=
  columnAt 2 7 3 216 (0,0,0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt7_surjective : Function.Surjective columnAt7 := by
  change ∀ p : Unknown 2 7 3, ∃ i : Fin 216, columnAt7 i = p
  decide +kernel

def columnAt8 : Fin 144 → Unknown 2 7 2 :=
  columnAt 2 7 2 144 (0,0,0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt8_surjective : Function.Surjective columnAt8 := by
  change ∀ p : Unknown 2 7 2, ∃ i : Fin 144, columnAt8 i = p
  decide +kernel

def columnAt9 : Fin 144 → Unknown 2 7 2 :=
  columnAt 2 7 2 144 (0,0,0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt9_surjective : Function.Surjective columnAt9 := by
  change ∀ p : Unknown 2 7 2, ∃ i : Fin 144, columnAt9 i = p
  decide +kernel

def columnAt10 : Fin 216 → Unknown 2 7 3 :=
  columnAt 2 7 3 216 (0,0,0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt10_surjective : Function.Surjective columnAt10 := by
  change ∀ p : Unknown 2 7 3, ∃ i : Fin 216, columnAt10 i = p
  decide +kernel

def columnAt11 : Fin 208 → Unknown 3 11 2 :=
  columnAt 3 11 2 208 (0,0,0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt11_surjective : Function.Surjective columnAt11 := by
  change ∀ p : Unknown 3 11 2, ∃ i : Fin 208, columnAt11 i = p
  decide +kernel

def columnAt12 : Fin 312 → Unknown 3 11 3 :=
  columnAt 3 11 3 312 (0,0,0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt12_surjective : Function.Surjective columnAt12 := by
  change ∀ p : Unknown 3 11 3, ∃ i : Fin 312, columnAt12 i = p
  decide +kernel

def columnAt13 : Fin 312 → Unknown 3 11 3 :=
  columnAt 3 11 3 312 (0,0,0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt13_surjective : Function.Surjective columnAt13 := by
  change ∀ p : Unknown 3 11 3, ∃ i : Fin 312, columnAt13 i = p
  decide +kernel

def columnAt14 : Fin 104 → Unknown 3 11 1 :=
  columnAt 3 11 1 104 (0,0,0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt14_surjective : Function.Surjective columnAt14 := by
  change ∀ p : Unknown 3 11 1, ∃ i : Fin 104, columnAt14 i = p
  decide +kernel

def columnAt15 : Fin 96 → Unknown 1 4 3 :=
  columnAt 1 4 3 96 (0,0,0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt15_surjective : Function.Surjective columnAt15 := by
  change ∀ p : Unknown 1 4 3, ∃ i : Fin 96, columnAt15 i = p
  decide +kernel

def columnAt16 : Fin 32 → Unknown 1 4 1 :=
  columnAt 1 4 1 32 (0,0,0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt16_surjective : Function.Surjective columnAt16 := by
  change ∀ p : Unknown 1 4 1, ∃ i : Fin 32, columnAt16 i = p
  decide +kernel

def columnAt17 : Fin 32 → Unknown 1 4 1 :=
  columnAt 1 4 1 32 (0,0,0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem columnAt17_surjective : Function.Surjective columnAt17 := by
  change ∀ p : Unknown 1 4 1, ∃ i : Fin 32, columnAt17 i = p
  decide +kernel

end RectangularH3.ElevenCore
