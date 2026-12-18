import SplitR8Physical179
import EarlyPacketLadder97

namespace RectangularH3.SmallWide.Split179
open RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split167
noncomputable section

/-- Physical charts with every tail in its original slot and, for donor
5, the unused thirteenth free slot at its first core coordinate. -/
theorem r8_donor_frames :
    ∃ (E5 : R8E5) (E6 : R8E6), R8Free5 E5 ∧ R8Free6 E6 := by
  let b0 : Fin 13 ↪ Fin 39 :=
    ⟨fun j => ⟨26+j.val,by have := j.isLt; omega⟩, by
      intro i j h
      apply Fin.ext
      have h' := congrArg Fin.val h
      change 26+i.val=26+j.val at h'
      omega⟩
  obtain ⟨E0,hE0⟩ := packet_pivot_equiv97 (show 26+13=39 by decide) b0
  obtain ⟨E5,hE5⟩ := packet_pivot_equiv97 (show 27+13=40 by decide) free14
  exact ⟨E5,E0,free14_places_tail E5 hE5,fun j => congrArg Fin.val (hE0 j)⟩

#print axioms r8_donor_frames
end
end RectangularH3.SmallWide.Split179
