import CenteredFloorRound

namespace RectangularH3.Centered.FloorRoster
open Packet Histogram
noncomputable section
variable {a b c r : ℕ}

structure Plan (a b r : ℕ) where
  ha : 0 < a
  hr : 0 < r
  next : Fin a → Fin a
  primary : Fin a → Fin a
  secondary : Fin a → Fin a
  tail : Fin a → ℕ
  diff : Fin a → ℕ
  mask : Fin a → ℕ
  tailFits : ∀ i, tail i ≤ size r i
  debt : ∀ i, size r i = (b-size r (next i)) + diff i
  protectedCore : ∀ i, diff i < size r i - tail i
  protectedTail : ∀ i, tail i ≤ diff i
  width : ∀ i j : Fin a, b-size r i ≤ size r j
  sizeFits : ∀ i : Fin a, size r i ≤ b

namespace Plan
def round (D : Plan a b r) : Round b r a :=
  makeRound D.ha D.hr D.next D.primary D.secondary D.tail D.diff D.mask
    D.tailFits D.debt D.protectedCore D.protectedTail D.width D.sizeFits

def paint (D : Plan a b r) (i : Fin a) (v : ℕ) : ℕ :=
  if (D.mask i).testBit v then (D.secondary i).val else (D.primary i).val

theorem paint_agrees (D : Plan a b r) (i : Fin a) (v : Fin (D.round.roster.n i)) :
    D.paint i v.val = (D.round.color (D.round.roster.block i v)).val :=
  paint_eq (b:=b) D.ha D.hr D.next D.primary D.secondary D.tail D.diff D.mask
    D.tailFits D.debt D.protectedCore D.protectedTail D.width D.sizeFits i v

/-- An accepted arithmetic plan uses its actual floor blocks and masks:
the arithmetic paint correspondence no longer needs a proof per entry. -/
theorem grid_of_acceptance (D : Plan a b r) (B : ∀ g, Bank D.round g c)
    (P : ∀ g, Bank.PairBook (B g))
    (cap : ∀ g t, t ≤ (B g).k+1 →
      paddedCount (B g).e ((P g).primaryWeight
        (D.paint ((B g).idx (P g).primary.succ))) t +
      paddedCount (B g).e ((P g).secondaryWeight
        (D.paint ((B g).idx (P g).secondary.succ))) ((B g).k+1-t) ≤ (B g).e)
    (demand : ∀ g, (B g).e * (B g).k - Fintype.card (Bank.SlotMap.Label (B g)) ≤ (P g).map.delivered) :
    GridSpan a b c r :=
  Bank.PairBook.grid_of_label_histograms B P
    (fun g => D.paint ((B g).idx (P g).primary.succ))
    (fun g => D.paint ((B g).idx (P g).secondary.succ))
    (fun _g v => D.paint_agrees _ v) (fun _g v => D.paint_agrees _ v) cap demand
end Plan

#print axioms Plan.grid_of_acceptance
end
end RectangularH3.Centered.FloorRoster
