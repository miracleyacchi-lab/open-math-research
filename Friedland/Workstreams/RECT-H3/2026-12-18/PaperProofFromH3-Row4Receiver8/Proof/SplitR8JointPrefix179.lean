import SplitR7JointPrefix178
import SplitR8Close179

namespace RectangularH3.SmallWide.Split179
open RectangularH3.Packet RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split176 RectangularH3.SmallWide.Split178

theorem open_receiver8 : ReceiverOpen 8 := by
  obtain ⟨_,_,h⟩ := receiver8_single_guard finSumFinEquiv finSumFinEquiv
  exact receiver_open_of_export h

theorem receivers_prefix8 : ReceiverPrefix 8 :=
  extend_receiver_prefix receivers_prefix7 8 (by decide) open_receiver8

theorem receivers012345678_ready_common :
    ∃ y : ListOf 593 66, ∃ z : ListOf 593 118,
      ∀ g : Fin 15, g.val≤8 → Nonempty (ReceiverReady roster next address y z g) :=
  ready_of_receiver_prefix receivers_prefix8

#print axioms receivers012345678_ready_common
end RectangularH3.SmallWide.Split179
