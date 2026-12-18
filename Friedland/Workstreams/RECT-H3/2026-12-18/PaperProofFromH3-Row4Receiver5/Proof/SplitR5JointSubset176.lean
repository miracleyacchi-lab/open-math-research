import SplitReceiverOpen176
import SplitR5Close176

namespace RectangularH3.SmallWide.Split176
open RectangularH3.Packet RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split175 RectangularH3.EarlyTransport46

theorem open_receiver5 : ReceiverOpen 5 := by
  obtain ⟨_,_,h⟩ := receiver5_single_guard finSumFinEquiv finSumFinEquiv
  exact receiver_open_of_export h

/-- A single raw pair works for these four slices, not four incompatible
existential choices of raw configurations. -/
theorem receivers2345_ready_common :
    ∃ y : ListOf 593 66, ∃ z : ListOf 593 118,
      ∀ g ∈ ({2,3,4,5} : Finset (Fin 15)),
        Nonempty (ReceiverReady roster next address y z g) := by
  apply common_receiver_opens
  intro g hg
  have he : g=2 ∨ g=3 ∨ g=4 ∨ g=5 := by simpa only [Finset.mem_insert,Finset.mem_singleton] using hg
  rcases he with rfl|rfl|rfl|rfl
  · exact open_receiver2
  · exact open_receiver3
  · exact open_receiver4
  · exact open_receiver5

theorem pilot_grid_of_receiver_opens (h : ∀ g : Fin 15, ReceiverOpen g) :
    GridSpan 15 66 118 593 := by
  obtain ⟨y,z,hy⟩ := common_receiver_opens Finset.univ (fun g _ => h g)
  exact grid_of_ready_receivers roster next address y z (fun g => hy g (Finset.mem_univ g))

#print axioms pilot_grid_of_receiver_opens
#print axioms receivers2345_ready_common
end RectangularH3.SmallWide.Split176
