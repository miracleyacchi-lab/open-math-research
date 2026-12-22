import CenteredCyclicBank
import CenteredDefaultPair

namespace RectangularH3.Centered.FloorRoster.Plan
open Packet Histogram
noncomputable section
variable {a b c r : ℕ}

def cyclicBanks (D : Plan a b r) (ha : 4 ≤ a) (hn : D.next = succ)
    (hc : ∀ g : Fin a, size r g + size r (reverse g ⟨0, by omega⟩) ≤ c) :
    ∀ g, Bank D.round g c :=
  fun g => bank D.round g (by omega) hn (hc g)

def cyclicPairs (D : Plan a b r) (ha : 4 ≤ a) (hn : D.next = succ)
    (hc : ∀ g : Fin a, size r g + size r (reverse g ⟨0, by omega⟩) ≤ c)
    (hp : ∀ g, size r (reverse g ⟨1, by omega⟩) ≤ (D.cyclicBanks ha hn hc g).e)
    (hs : ∀ g, size r (reverse g ⟨2, by omega⟩) ≤ (D.cyclicBanks ha hn hc g).e) :
    ∀ g, Bank.PairBook (D.cyclicBanks ha hn hc g) :=
  fun g => Bank.PairBook.firstTwo _ (show 2 ≤ a-2 by omega) (hp g) (hs g)

/-- Closed geometric handoff for the published cyclic floor labels: proofs
of the numerical record tests suffice, with no auxiliary schedule data. -/
theorem grid_of_cyclic_acceptance (D : Plan a b r) (ha : 4 ≤ a) (hn : D.next = succ)
    (hc : ∀ g : Fin a, size r g + size r (reverse g ⟨0, by omega⟩) ≤ c)
    (hp : ∀ g, size r (reverse g ⟨1, by omega⟩) ≤ (D.cyclicBanks ha hn hc g).e)
    (hs : ∀ g, size r (reverse g ⟨2, by omega⟩) ≤ (D.cyclicBanks ha hn hc g).e)
    (cap : ∀ g t, t ≤ (D.cyclicBanks ha hn hc g).k + 1 →
      paddedCount (D.cyclicBanks ha hn hc g).e
        ((D.cyclicPairs ha hn hc hp hs g).primaryWeight (D.paint (reverse g ⟨1, by omega⟩))) t +
      paddedCount (D.cyclicBanks ha hn hc g).e
        ((D.cyclicPairs ha hn hc hp hs g).secondaryWeight (D.paint (reverse g ⟨2, by omega⟩)))
        ((D.cyclicBanks ha hn hc g).k+1-t) ≤ (D.cyclicBanks ha hn hc g).e)
    (demand : ∀ g, (D.cyclicBanks ha hn hc g).e * (D.cyclicBanks ha hn hc g).k -
      Fintype.card (Bank.SlotMap.Label (D.cyclicBanks ha hn hc g)) ≤
      (D.cyclicPairs ha hn hc hp hs g).map.delivered) :
    GridSpan a b c r :=
  D.grid_of_acceptance (D.cyclicBanks ha hn hc) (D.cyclicPairs ha hn hc hp hs) cap demand

#print axioms grid_of_cyclic_acceptance
end
end RectangularH3.Centered.FloorRoster.Plan
