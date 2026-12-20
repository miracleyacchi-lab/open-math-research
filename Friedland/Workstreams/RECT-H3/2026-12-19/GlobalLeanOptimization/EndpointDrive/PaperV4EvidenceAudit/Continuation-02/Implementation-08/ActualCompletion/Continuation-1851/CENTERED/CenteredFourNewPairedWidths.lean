import CenteredPairedWidth41_43
import CenteredPairedWidth41_58
import CenteredPairedWidth41_77
import CenteredPairedWidth42_55

namespace RectangularH3.Centered.FloorRoster
/-- Exact paired-branch partial cover by four checked widths. -/
theorem paired_four_new_widths {a b c : ℕ}
    (hw : (a=41 ∧ (b=43 ∨ b=58 ∨ b=77)) ∨ (a=42 ∧ b=55))
    (h : ResidueGridAudit.pairedShape a b c = true) :
    GridSpan a b c (expected a b c) := by
  rcases hw with ⟨rfl,rfl|rfl|rfl⟩ | ⟨rfl,rfl⟩
  · exact paired_41_43_shape c h
  · exact paired_41_58_shape c h
  · exact paired_41_77_shape c h
  · exact paired_42_55_shape c h

#print axioms paired_four_new_widths
end RectangularH3.Centered.FloorRoster
