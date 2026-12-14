import JoinedCoverage
namespace ResearchVerification.Friedland.SquareH2.Collected
open SquareWidthAnchors Additional
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def known : Array (ℕ × ℕ) := #[(12,12),(8,15),(10,10),(8,16),(8,9),(8,10),(9,10),(9,12),(11,11),(9,9),(9,11),(9,15),(11,12),(13,13),(12,14),(11,15),(13,14),(10,16),(14,14),(11,16),(14,15),(14,17),(15,15),(14,16),(12,17),(10,17),(9,18),(11,17),(13,15),(13,17),(9,21),(13,16),(13,18)]
def knownAt (i : Fin 33) := known[i.val]?.getD (0,0)

theorem accounting : ∀ i : Fin 107,
    (∃ j, SourceAxes.item i = knownAt j) ∨
    (∃ j, SourceAxes.item i = Fixed74.pair j) := by decide +kernel

def Known := ∀ j, BoundedSquare (knownAt j).1 (knownAt j).2
def OriginalWidth := ∀ a : ℕ, 8 ≤ a → ∀ m : ℕ, a ≤ m →
    (∀ i, ((SourceAxes.item i).1=a ∧ (SourceAxes.item i).2 ≤ m ∧
      (SourceAxes.item i).2%2=m%2 ∧
      expected a m=expected a (SourceAxes.item i).2+a*((m-(SourceAxes.item i).2)/2)) →
      BoundedSquare a (SourceAxes.item i).2) → BoundedSquare a m

theorem width (ho : OriginalWidth) (hk : Known) : WidthStep := by
  intro a m ha hm h
  apply ho a ha m hm
  intro i
  rcases accounting i with ⟨j,hj⟩|⟨j,hj⟩
  · rw [hj]
    intro h
    exact h.1 ▸ hk j
  · rw [hj]
    exact h j
#print axioms accounting
#print axioms width
end ResearchVerification.Friedland.SquareH2.Collected
