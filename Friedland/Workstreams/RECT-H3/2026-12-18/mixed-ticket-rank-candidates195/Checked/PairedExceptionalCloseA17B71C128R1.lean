import PairedExceptionalOrdinaryA17B71C128TagsR1
import PairedOrdinaryPhysical194

namespace RectangularH3.SmallWide.Paired186.InputA17B71C128.R1
open Matrix RectangularH3.Packet RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split186
noncomputable section

def ordinaryPhysical (s : Fin 42) : PhysicalMiddleSeat (c:=128) roster next (withSplitAddress roster coreWidth tailWidth ink) frameR1 (1 : Fin 17) (mark (ordSeat s)) := by
  refine catalog_physical_seat194 middleR1 s (mark (ordSeat s)) start label_readback maskR1 ?_ ?_
  · intro j i hi k hk
    have hh := mask_forward_eval s i hi k
    rw [← hk, Equiv.apply_symm_apply] at hh
    exact (mark_readback (ordSeat s) j).trans hh
  · intro y z hy j l ht
    exact raw_origin frameR1 y z hy (ordSeat s) j ((tagAgreeR1 s j).trans ht)

structure OverlapSeats where
  seat36 : PhysicalMiddleSeat (c:=128) roster next (withSplitAddress roster coreWidth tailWidth ink) frameR1 (1 : Fin 17) (mark 36)
  seat37 : PhysicalMiddleSeat (c:=128) roster next (withSplitAddress roster coreWidth tailWidth ink) frameR1 (1 : Fin 17) (mark 37)


theorem receiver_of_overlap (x : OverlapSeats) :
    Nonempty (PairedReceiptCertificate (b:=71) (c:=128) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (1 : Fin 17)) := by
  refine paired_certificate_of_physical_seats roster next (withSplitAddress roster coreWidth tailWidth ink)
    frameR1 (1 : Fin 17) noFixed (finSumFinEquiv.trans (finCongr (by decide +kernel)))
    mark (thirdData.slot (by decide)) (fun o => massOverlap o (next o))
    (thirdData.mark_exterior thirdChecks roster label_readback) (thirdData.mark_fits thirdChecks (by decide)) ?_
  intro s
  apply Classical.choice
  fin_cases s
  · exact ⟨ordinaryPhysical 0⟩
  · exact ⟨ordinaryPhysical 1⟩
  · exact ⟨ordinaryPhysical 2⟩
  · exact ⟨ordinaryPhysical 3⟩
  · exact ⟨ordinaryPhysical 4⟩
  · exact ⟨ordinaryPhysical 5⟩
  · exact ⟨ordinaryPhysical 6⟩
  · exact ⟨ordinaryPhysical 7⟩
  · exact ⟨ordinaryPhysical 8⟩
  · exact ⟨ordinaryPhysical 9⟩
  · exact ⟨ordinaryPhysical 10⟩
  · exact ⟨ordinaryPhysical 11⟩
  · exact ⟨ordinaryPhysical 12⟩
  · exact ⟨ordinaryPhysical 13⟩
  · exact ⟨ordinaryPhysical 14⟩
  · exact ⟨ordinaryPhysical 15⟩
  · exact ⟨ordinaryPhysical 16⟩
  · exact ⟨ordinaryPhysical 17⟩
  · exact ⟨ordinaryPhysical 18⟩
  · exact ⟨ordinaryPhysical 19⟩
  · exact ⟨ordinaryPhysical 20⟩
  · exact ⟨ordinaryPhysical 21⟩
  · exact ⟨ordinaryPhysical 22⟩
  · exact ⟨ordinaryPhysical 23⟩
  · exact ⟨ordinaryPhysical 24⟩
  · exact ⟨ordinaryPhysical 25⟩
  · exact ⟨ordinaryPhysical 26⟩
  · exact ⟨ordinaryPhysical 27⟩
  · exact ⟨ordinaryPhysical 28⟩
  · exact ⟨ordinaryPhysical 29⟩
  · exact ⟨ordinaryPhysical 30⟩
  · exact ⟨ordinaryPhysical 31⟩
  · exact ⟨ordinaryPhysical 32⟩
  · exact ⟨ordinaryPhysical 33⟩
  · exact ⟨ordinaryPhysical 34⟩
  · exact ⟨ordinaryPhysical 35⟩
  · exact ⟨x.seat36⟩
  · exact ⟨x.seat37⟩
  · exact ⟨ordinaryPhysical 36⟩
  · exact ⟨ordinaryPhysical 37⟩
  · exact ⟨ordinaryPhysical 38⟩
  · exact ⟨ordinaryPhysical 39⟩
  · exact ⟨ordinaryPhysical 40⟩
  · exact ⟨ordinaryPhysical 41⟩

#print axioms receiver_of_overlap
end
end RectangularH3.SmallWide.Paired186.InputA17B71C128.R1
