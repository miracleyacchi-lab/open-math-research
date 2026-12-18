import SplitR12JointPrefix183
import SplitR13Close184

namespace RectangularH3.SmallWide.Split184
open RectangularH3.Packet RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split176 RectangularH3.SmallWide.Split178 RectangularH3.SmallWide.Split183

theorem open_receiver13 : ReceiverOpen 13 := by
  obtain ⟨_,h⟩ := receiver13_single_guard finSumFinEquiv finSumFinEquiv
  exact receiver_open_of_export h

theorem receivers_prefix13 : ReceiverPrefix 13 :=
  extend_receiver_prefix receivers_prefix12 13 (by decide) open_receiver13

#print axioms receivers_prefix13
end RectangularH3.SmallWide.Split184
