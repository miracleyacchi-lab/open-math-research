import SplitReceiverPrefix178
import SplitR7Close178

namespace RectangularH3.SmallWide.Split178
open RectangularH3.Packet RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split176

theorem open_receiver7 : ReceiverOpen 7 := by
  obtain ⟨_,_,h⟩ := receiver7_single_guard finSumFinEquiv finSumFinEquiv
  exact receiver_open_of_export h

theorem receivers_prefix7 : ReceiverPrefix 7 :=
  extend_receiver_prefix receivers_prefix6 7 (by decide) open_receiver7

theorem receivers01234567_ready_common :
    ∃ y : ListOf 593 66, ∃ z : ListOf 593 118,
      ∀ g : Fin 15, g.val≤7 → Nonempty (ReceiverReady roster next address y z g) :=
  ready_of_receiver_prefix receivers_prefix7

#print axioms receivers01234567_ready_common
end RectangularH3.SmallWide.Split178
