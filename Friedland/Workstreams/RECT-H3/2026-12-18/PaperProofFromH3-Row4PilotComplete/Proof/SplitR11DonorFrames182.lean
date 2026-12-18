import SplitR11Physical182
import EarlyPacketLadder97

namespace RectangularH3.SmallWide.Split182
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split167 RectangularH3.SmallWide.Split168
noncomputable section

theorem r11_donor_frames :
    ∃ (E8 : R11E8) (E9 : R11E9), R11Free8 E8 ∧ R11Free9 E9 := by
  let b8 : Fin 13 ↪ Fin 39 :=
    ⟨fun j => ⟨26+j.val,by have := j.isLt; omega⟩, by
      intro i j h
      apply Fin.ext
      have h' := congrArg Fin.val h
      change 26+i.val=26+j.val at h'
      omega⟩
  obtain ⟨E8,hE8⟩ := packet_pivot_equiv97 (show 26+13=39 by decide) b8
  obtain ⟨E9,hE9⟩ := packet_pivot_equiv97 (show 27+13=40 by decide) free14
  exact ⟨E8, E9, fun j => congrArg Fin.val (hE8 j), free14_places_tail E9 hE9⟩

#print axioms r11_donor_frames

end
end RectangularH3.SmallWide.Split182
