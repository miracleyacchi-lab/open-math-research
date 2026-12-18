import SplitR8JointPrefix179
import SplitR9Close180

namespace RectangularH3.SmallWide.Split180
open RectangularH3.Packet RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split176 RectangularH3.SmallWide.Split178 RectangularH3.SmallWide.Split179

theorem open_receiver9 : ReceiverOpen 9 := by
  obtain ⟨_,_,h⟩ := receiver9_single_guard finSumFinEquiv finSumFinEquiv
  exact receiver_open_of_export h

theorem receivers_prefix9 : ReceiverPrefix 9 :=
  extend_receiver_prefix receivers_prefix8 9 (by decide) open_receiver9

theorem receivers0123456789_ready_common :
    ∃ y : ListOf 593 66, ∃ z : ListOf 593 118,
      ∀ g : Fin 15, g.val≤9 → Nonempty (ReceiverReady roster next address y z g) :=
  ready_of_receiver_prefix receivers_prefix9

#print axioms receivers0123456789_ready_common
end RectangularH3.SmallWide.Split180
