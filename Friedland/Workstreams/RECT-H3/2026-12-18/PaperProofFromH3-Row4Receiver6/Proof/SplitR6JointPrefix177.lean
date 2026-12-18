import SplitR6JointSubset177
import SplitR0Open177
import SplitR1Open177

namespace RectangularH3.SmallWide.Split177
open RectangularH3.Packet RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split176

theorem receivers0123456_ready_common :
    ∃ y : ListOf 593 66, ∃ z : ListOf 593 118,
      ∀ g ∈ ({0,1,2,3,4,5,6} : Finset (Fin 15)),
        Nonempty (ReceiverReady roster next address y z g) := by
  apply common_receiver_opens
  intro g hg
  have he : g=0 ∨ g=1 ∨ g=2 ∨ g=3 ∨ g=4 ∨ g=5 ∨ g=6 := by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hg
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact receiver0_open
  · exact open_receiver1
  · exact open_receiver2
  · exact open_receiver3
  · exact open_receiver4
  · exact open_receiver5
  · exact open_receiver6

#print axioms receivers0123456_ready_common
end RectangularH3.SmallWide.Split177
