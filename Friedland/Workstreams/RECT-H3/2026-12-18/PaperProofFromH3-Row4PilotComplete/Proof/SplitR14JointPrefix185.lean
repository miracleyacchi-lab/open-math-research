import SplitR13JointPrefix184
import SplitR14Close185

namespace RectangularH3.SmallWide.Split185
open RectangularH3.Packet RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split176 RectangularH3.SmallWide.Split178 RectangularH3.SmallWide.Split184

theorem open_receiver14 : ReceiverOpen 14 := by
  obtain ⟨_,_,h⟩ := receiver14_single_guard finSumFinEquiv finSumFinEquiv
  exact receiver_open_of_export h

theorem receivers_prefix14 : ReceiverPrefix 14 :=
  extend_receiver_prefix receivers_prefix13 14 (by decide) open_receiver14

#print axioms receivers_prefix14
end RectangularH3.SmallWide.Split185
