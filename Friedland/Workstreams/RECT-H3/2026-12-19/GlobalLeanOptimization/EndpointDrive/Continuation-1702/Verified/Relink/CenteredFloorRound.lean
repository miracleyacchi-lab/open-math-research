import CenteredFloorRoster

namespace RectangularH3.Centered.FloorRoster
open Packet
variable {a r b : ℕ}

def makeRound (ha : 0 < a) (hr : 0 < r)
    (next primary secondary : Fin a → Fin a) (tail diff mask : Fin a → ℕ)
    (ht : ∀ i, tail i ≤ size r i)
    (hd : ∀ i, size r i = (b-size r (next i)) + diff i)
    (hk : ∀ i, diff i < size r i - tail i)
    (hq : ∀ i, tail i ≤ diff i)
    (hw : ∀ i j : Fin a, b-size r i ≤ size r j)
    (hs : ∀ i : Fin a, size r i ≤ b) : Round b r a where
  roster := make ha hr
  next := next
  core := fun i => size r i - tail i
  tail := tail
  diff := diff
  color := fun l =>
    let i := owner hr l ha
    if (mask i).testBit (l.val - offset a r i.val) then secondary i else primary i
  isTail := fun l =>
    let i := owner hr l ha
    decide (size r i-tail i ≤ l.val-offset a r i.val)
  split := by intro i; change size r i = size r i-tail i+tail i; have := ht i; omega
  debt := hd
  core_cap := hk
  tail_cap := hq
  width := hw
  size := hs
  color_tail := by
    intro i j
    change Fin (size r i) at j
    change decide (size r (owner hr (block ha i j) ha)-tail (owner hr (block ha i j) ha) ≤
      (block ha i j).val-offset a r (owner hr (block ha i j) ha).val) =
      decide (size r i-tail i ≤ j.val)
    rw [owner_block]
    change decide (size r i-tail i ≤ (offset a r i.val+j.val)-offset a r i.val) = _
    rw [Nat.add_sub_cancel_left]

theorem paint_eq (ha : 0 < a) (hr : 0 < r)
    (next primary secondary : Fin a → Fin a) (tail diff mask : Fin a → ℕ)
    (ht hd hk hq hw hs) (i : Fin a) (v : Fin (size r i)) :
    (if (mask i).testBit v.val then (secondary i).val else (primary i).val) =
    ((makeRound (b:=b) ha hr next primary secondary tail diff mask ht hd hk hq hw hs).color
      (block ha i v)).val := by
  unfold makeRound
  dsimp only
  rw [owner_block]
  change _ = (if (mask i).testBit (offset a r i.val+v.val-offset a r i.val)
      then secondary i else primary i).val
  rw [Nat.add_sub_cancel_left]
  split <;> rfl

#print axioms paint_eq
end RectangularH3.Centered.FloorRoster
