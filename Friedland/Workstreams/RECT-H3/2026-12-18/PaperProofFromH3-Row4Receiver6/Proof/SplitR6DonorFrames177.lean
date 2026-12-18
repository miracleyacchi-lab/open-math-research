import SplitR6Physical177
import EarlyPacketLadder97

namespace RectangularH3.SmallWide.Split177
open RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split167
noncomputable section

/-- Physical charts with every tail in its original slot and, for donor
3, the unused thirteenth free slot at its first core coordinate. -/
theorem r6_donor_frames :
    ∃ (E3 : R6E3) (E4 : R6E4), R6Free3 E3 ∧ R6Free4 E4 := by
  let b0 : Fin 13 ↪ Fin 39 :=
    ⟨fun j => ⟨26+j.val,by have := j.isLt; omega⟩, by
      intro i j h
      apply Fin.ext
      have h' := congrArg Fin.val h
      change 26+i.val=26+j.val at h'
      omega⟩
  obtain ⟨E0,hE0⟩ := packet_pivot_equiv97 (show 26+13=39 by decide) b0
  obtain ⟨E3,hE3⟩ := packet_pivot_equiv97 (show 27+13=40 by decide) free14
  exact ⟨E3,E0,free14_places_tail E3 hE3,fun j => congrArg Fin.val (hE0 j)⟩

#print axioms r6_donor_frames
end
end RectangularH3.SmallWide.Split177
