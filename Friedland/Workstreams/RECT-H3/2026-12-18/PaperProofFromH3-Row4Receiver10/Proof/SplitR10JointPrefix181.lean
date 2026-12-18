import SplitR9JointPrefix180
import SplitR10Close181

namespace RectangularH3.SmallWide.Split181
open RectangularH3.Packet RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split176 RectangularH3.SmallWide.Split178 RectangularH3.SmallWide.Split180

theorem open_receiver10 : ReceiverOpen 10 := by
  obtain ⟨_,_,h⟩ := receiver10_single_guard finSumFinEquiv finSumFinEquiv
  exact receiver_open_of_export h

theorem receivers_prefix10 : ReceiverPrefix 10 :=
  extend_receiver_prefix receivers_prefix9 10 (by decide) open_receiver10

theorem receivers012345678910_ready_common :
    ∃ y : ListOf 593 66, ∃ z : ListOf 593 118,
      ∀ g : Fin 15, g.val≤10 → Nonempty (ReceiverReady roster next address y z g) :=
  ready_of_receiver_prefix receivers_prefix10

#print axioms receivers012345678910_ready_common
end RectangularH3.SmallWide.Split181
