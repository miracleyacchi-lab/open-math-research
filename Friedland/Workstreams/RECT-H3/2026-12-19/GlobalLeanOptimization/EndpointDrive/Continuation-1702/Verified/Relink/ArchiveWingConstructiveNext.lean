import PencilWideGate
import MidSpareCritical

namespace RectangularH3.Backwards107

/-- The actual geometric subset of Archive.wingEarly given by the
existing pencil and spare-owner constructions. This retains every
width/height guard and assumes no Archive witness. -/
def archiveWingConstructiveHitNext (a b c : ℕ) : Prop :=
  (13≤a ∧ a≤24 ∧ a≤b ∧ b≤64 ∧ c≤L a b+4) ∧
  (ShortPencil.Wide.Certified a b c ∨
    Packet.Multi.Spare.Slice a b c (expected a b c) ∨
    Packet.Multi.Spare.Slice b a c (expected a b c))

theorem archive_wing_constructive_grid_next {a b c : ℕ}
    (hs : Strict a b c) (hh : archiveWingConstructiveHitNext a b c) :
    GridSpan a b c (expected a b c) := by
  rcases hh.2 with hp | hp
  · exact ShortPencil.Wide.certified_grid hp
  · exact Packet.Multi.Spare.grid_slice hs hp

theorem archive_wing_13_13_14_next : GridSpan 13 13 14 (expected 13 13 14) :=
  archive_wing_constructive_grid_next (by constructor <;> decide)
    ⟨by decide, Or.inl ShortPencil.Wide.first_seed⟩

#print axioms archive_wing_constructive_grid_next
#print axioms archive_wing_13_13_14_next
end RectangularH3.Backwards107
