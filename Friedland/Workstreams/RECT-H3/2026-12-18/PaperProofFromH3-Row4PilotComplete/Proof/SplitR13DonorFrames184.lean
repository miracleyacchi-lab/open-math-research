import SplitR13Physical184
import EarlyPacketLadder97

namespace RectangularH3.SmallWide.Split184
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split167 RectangularH3.SmallWide.Split168
noncomputable section

theorem r13_donor_frames :
    ∃ (E11 : R13E11), R13Free11 E11 := by
  obtain ⟨E11,hE11⟩ := packet_pivot_equiv97 (show 27+13=40 by decide) free14
  exact ⟨E11, free14_places_tail E11 hE11⟩

#print axioms r13_donor_frames

end
end RectangularH3.SmallWide.Split184
