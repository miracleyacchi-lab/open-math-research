import SplitR5Physical176
import EarlyPacketLadder97

namespace RectangularH3.SmallWide.Split176
open RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split167
noncomputable section

/-- Physical charts with every tail in its original slot and, for donor
3, the unused thirteenth free slot at its first core coordinate. -/
theorem r5_donor_frames :
    ∃ (E2 : R5E2) (E3 : R5E3), R5Free2 E2 ∧ R5Free3 E3 := by
  let b0 : Fin 13 ↪ Fin 39 :=
    ⟨fun j => ⟨26+j.val,by have := j.isLt; omega⟩, by
      intro i j h
      apply Fin.ext
      have h' := congrArg Fin.val h
      change 26+i.val=26+j.val at h'
      omega⟩
  obtain ⟨E2,hE2⟩ := packet_pivot_equiv97 (show 26+13=39 by decide) b0
  obtain ⟨E3,hE3⟩ := packet_pivot_equiv97 (show 27+13=40 by decide) free14
  exact ⟨E2,E3,fun j => congrArg Fin.val (hE2 j),free14_places_tail E3 hE3⟩

#print axioms r5_donor_frames
end
end RectangularH3.SmallWide.Split176
