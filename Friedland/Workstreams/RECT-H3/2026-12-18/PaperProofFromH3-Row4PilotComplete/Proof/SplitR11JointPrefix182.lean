import SplitR10JointPrefix181
import SplitR11Close182

namespace RectangularH3.SmallWide.Split182
open RectangularH3.Packet RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split176 RectangularH3.SmallWide.Split178 RectangularH3.SmallWide.Split181

theorem open_receiver11 : ReceiverOpen 11 := by
  obtain ⟨_,_,h⟩ := receiver11_single_guard finSumFinEquiv finSumFinEquiv
  exact receiver_open_of_export h

theorem receivers_prefix11 : ReceiverPrefix 11 :=
  extend_receiver_prefix receivers_prefix10 11 (by decide) open_receiver11

#print axioms receivers_prefix11
end RectangularH3.SmallWide.Split182
