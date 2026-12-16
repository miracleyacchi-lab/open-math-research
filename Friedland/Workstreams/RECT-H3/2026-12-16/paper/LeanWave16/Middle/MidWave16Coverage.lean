import MidMaskAll
import MidMoreRotor
import MidSpareCritical
import Wave14FamilyRoutes

namespace RectangularH3.MidWave16

open Packet

def Extended (a b c : ℕ) : Prop :=
  Mask.TotalKeys a b c ∨ Triple.InList Triple.data0 a b c

theorem grid_extended {a b c : ℕ} (hs : Strict a b c) (h : Extended a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h|h
  · exact Mask.grid_total hs h
  obtain ⟨_,hp⟩ := Triple.checked_list Triple.verified0 h
  have hb := hs.ordered₂
  exact Triple.grid_probe hs.first (hs.first.trans hs.ordered₁) (by omega) hp

def Covered (a b c : ℕ) : Prop :=
  let r := expected a b c
  (Multi.Spare.Slice a b c r ∨ Multi.Spare.Slice b a c r) ∨
  Boundary.Matching.Covers a b c ∨
  SubmissionWave14.SlicedZero a b c ∨
  Extended a b c

theorem grid_covered {a b c : ℕ} (hs : Strict a b c) (h : Covered a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h|h|h|h
  · exact Multi.Spare.grid_slice hs h
  · exact Boundary.Matching.grid_of_cover hs h
  · exact SubmissionWave14.grid_sliced_zero h
  exact grid_extended hs h

theorem span_covered {a b c : ℕ} (hs : Strict a b c) (h : Covered a b c) :
    SpanAt a b c := complex_of_grid (grid_covered hs h)

#print axioms grid_extended
#print axioms span_covered
end RectangularH3.MidWave16
