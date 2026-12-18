import SplitR4Physical175
import EarlyPacketLadder97

namespace RectangularH3.SmallWide.Split175
open RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split167
noncomputable section

/-- Physical charts with every tail in its original slot and, for donor
1, the unused thirteenth free slot at its first core coordinate. -/
theorem r4_donor_frames :
    ∃ (E1 : R4E1) (E2 : R4E2), R4Free1 E1 ∧ R4Free2 E2 := by
  let b0 : Fin 13 ↪ Fin 39 :=
    ⟨fun j => ⟨26+j.val,by have := j.isLt; omega⟩, by
      intro i j h
      apply Fin.ext
      have h' := congrArg Fin.val h
      change 26+i.val=26+j.val at h'
      omega⟩
  obtain ⟨E0,hE0⟩ := packet_pivot_equiv97 (show 26+13=39 by decide) b0
  obtain ⟨E1,hE1⟩ := packet_pivot_equiv97 (show 27+13=40 by decide) free14
  exact ⟨E1,E0,free14_places_tail E1 hE1,fun j => congrArg Fin.val (hE0 j)⟩

#print axioms r4_donor_frames
end
end RectangularH3.SmallWide.Split175
