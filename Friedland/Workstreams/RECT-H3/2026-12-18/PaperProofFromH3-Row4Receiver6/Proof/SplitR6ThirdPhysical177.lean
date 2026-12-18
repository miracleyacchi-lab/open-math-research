import SplitReceiver6Third177
import SplitR6PhysicalData177

namespace RectangularH3.SmallWide.Split177
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
noncomputable section

set_option maxHeartbeats 2000000 in
theorem r6_physical_third_list (s : Fin 39) :
    (r6PhysicalRows s).map R6Desc.third = r6ThirdReceipt s := by
  fin_cases s <;> decide +kernel

theorem r6_third_eq_physical (s : Fin 39) (j : Fin 27) :
    r6Third s j = r6PhysicalThird s j := by
  apply Fin.ext
  rw [r6_third_mark_receipt]
  let h : j.val<(r6PhysicalRows s).length :=
    Nat.lt_of_lt_of_eq j.isLt (r6PhysicalChecks s).1.symm
  have hm : j.val<((r6PhysicalRows s).map R6Desc.third).length := by
    simpa only [List.length_map] using h
  have he := r6_physical_third_list s
  have hr : j.val<(r6ThirdReceipt s).length := he ▸ hm
  change (r6ThirdReceipt s)[j.val]! = ((r6PhysicalRows s)[j.val]'h).third
  exact (getElem!_pos (r6ThirdReceipt s) j.val hr).trans
    (((List.getElem_of_eq he hm).symm).trans (List.getElem_map _))

theorem r6_physical_third_of_full
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (hfull : ∀ t : Exterior roster next 6, vecMul (z t.val) G=axis (thirdAssigned 6 t.val))
    (s : Fin 39) (j : Fin 27) : vecMul (z (r6PhysicalThird s j)) G=axis s := by
  rw [← r6_third_eq_physical]
  exact r6_third_of_full z G hfull s j

#print axioms r6_third_eq_physical
#print axioms r6_physical_third_of_full
end
end RectangularH3.SmallWide.Split177
