import SplitR11JointPrefix182
import SplitR12Close183

namespace RectangularH3.SmallWide.Split183
open RectangularH3.Packet RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split176 RectangularH3.SmallWide.Split178 RectangularH3.SmallWide.Split182

theorem open_receiver12 : ReceiverOpen 12 := by
  obtain ⟨_,_,h⟩ := receiver12_single_guard finSumFinEquiv finSumFinEquiv
  exact receiver_open_of_export h

theorem receivers_prefix12 : ReceiverPrefix 12 :=
  extend_receiver_prefix receivers_prefix11 12 (by decide) open_receiver12

#print axioms receivers_prefix12
end RectangularH3.SmallWide.Split183
