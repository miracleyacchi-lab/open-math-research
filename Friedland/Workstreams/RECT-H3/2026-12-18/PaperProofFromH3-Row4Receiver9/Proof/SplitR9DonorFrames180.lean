import SplitR9Physical180
import EarlyPacketLadder97

namespace RectangularH3.SmallWide.Split180
open RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split167
noncomputable section

/-- Physical charts with every tail in its original slot and, for donor
7, the unused thirteenth free slot at its first core coordinate. -/
theorem r9_donor_frames :
    ∃ (E6 : R9E6) (E7 : R9E7), R9Free6 E6 ∧ R9Free7 E7 := by
  let b0 : Fin 13 ↪ Fin 39 :=
    ⟨fun j => ⟨26+j.val,by have := j.isLt; omega⟩, by
      intro i j h
      apply Fin.ext
      have h' := congrArg Fin.val h
      change 26+i.val=26+j.val at h'
      omega⟩
  obtain ⟨E6,hE6⟩ := packet_pivot_equiv97 (show 26+13=39 by decide) b0
  obtain ⟨E7,hE7⟩ := packet_pivot_equiv97 (show 27+13=40 by decide) free14
  exact ⟨E6,E7,fun j => congrArg Fin.val (hE6 j),free14_places_tail E7 hE7⟩

#print axioms r9_donor_frames
end
end RectangularH3.SmallWide.Split180
