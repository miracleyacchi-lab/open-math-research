import SplitR14Physical185
import EarlyPacketLadder97

namespace RectangularH3.SmallWide.Split185
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split167 RectangularH3.SmallWide.Split168
noncomputable section

theorem r14_donor_frames :
    ∃ (E11 : R14E11) (E12 : R14E12), R14Free11 E11 ∧ R14Free12 E12 := by
  obtain ⟨E11,hE11⟩ := packet_pivot_equiv97 (show 27+13=40 by decide) free14
  let b12 : Fin 13 ↪ Fin 39 :=
    ⟨fun j => ⟨if j.val<11 then 14+j.val else j.val-11,
      by have := j.isLt; split <;> omega⟩, by
      intro i j h
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      have h' := congrArg Fin.val h
      change (if i.val<11 then 14+i.val else i.val-11) =
        (if j.val<11 then 14+j.val else j.val-11) at h'
      split at h' <;> split at h' <;> omega⟩
  obtain ⟨E12,hE12⟩ := packet_pivot_equiv97 (show 26+13=39 by decide) b12
  have htail12 : R14Free12 E12 := by
    intro j hj
    rw [hE12]
    change (if j.val<11 then 14+j.val else j.val-11)=_
    rw [if_pos hj]
  exact ⟨E11, E12, free14_places_tail E11 hE11, htail12⟩

#print axioms r14_donor_frames

end
end RectangularH3.SmallWide.Split185
