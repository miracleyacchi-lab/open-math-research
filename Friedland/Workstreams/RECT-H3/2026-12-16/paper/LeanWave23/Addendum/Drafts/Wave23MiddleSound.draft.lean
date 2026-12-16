import MidAllMaskClipResidual

namespace RectangularH3.SubmissionWave23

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


#print axioms middle22_grid
#print axioms middle22_count
#print axioms middle22_long
end RectangularH3.SubmissionWave23
