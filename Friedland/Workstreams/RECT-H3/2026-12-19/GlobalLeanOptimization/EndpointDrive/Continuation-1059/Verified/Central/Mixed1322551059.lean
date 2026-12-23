import AllBreakMixedRows1059
namespace RectangularH3.Backwards107

/-- One common palette for all actual phases of the rank-179 window.
Both ordinary and marked branches occur. -/
def mixed132255Palette1059 (_prior mi mp mg : ℕ) : ℕ :=
  if mi=14 ∧ mp=14 then if mg=13 then 2 else 18 else 0

theorem mixed132255_break_rows1059 :
    mixedBreakRows1059 13 22 55 mixed132255Palette1059 := by decide

theorem mixed132255_hit1059 : mixedShortHit0853 13 22 55 :=
  mixed_short_of_all_phase1015 (all_phase_mixed_of_break_rows1059 mixed132255_break_rows1059)

#print axioms mixed132255_break_rows1059
#print axioms mixed132255_hit1059
end RectangularH3.Backwards107
