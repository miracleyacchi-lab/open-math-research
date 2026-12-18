import SplitR12Physical183
import EarlyPacketLadder97

namespace RectangularH3.SmallWide.Split183
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split167 RectangularH3.SmallWide.Split168
noncomputable section

theorem r12_donor_frames :
    ∃ (E9 : R12E9) (E10 : R12E10), R12Free9 E9 ∧ R12Free10 E10 := by
  obtain ⟨E9,hE9⟩ := packet_pivot_equiv97 (show 27+13=40 by decide) free14
  let b10 : Fin 13 ↪ Fin 39 :=
    ⟨fun j => ⟨26+j.val,by have := j.isLt; omega⟩, by
      intro i j h
      apply Fin.ext
      have h' := congrArg Fin.val h
      change 26+i.val=26+j.val at h'
      omega⟩
  obtain ⟨E10,hE10⟩ := packet_pivot_equiv97 (show 26+13=39 by decide) b10
  exact ⟨E9, E10, free14_places_tail E9 hE9, fun j => congrArg Fin.val (hE10 j)⟩

#print axioms r12_donor_frames

end
end RectangularH3.SmallWide.Split183
