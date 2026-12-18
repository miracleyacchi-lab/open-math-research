import SplitR5JointSubset176
import SplitR6Close177

namespace RectangularH3.SmallWide.Split177
open RectangularH3.Packet RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split175 RectangularH3.SmallWide.Split176

theorem open_receiver6 : ReceiverOpen 6 := by
  obtain ⟨_,_,h⟩ := receiver6_single_guard finSumFinEquiv finSumFinEquiv
  exact receiver_open_of_export h

#print axioms open_receiver6
end RectangularH3.SmallWide.Split177
