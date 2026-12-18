import SplitReceiver3Third174
import SplitR3PhysicalData174

namespace RectangularH3.SmallWide.Split174
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
noncomputable section

set_option maxHeartbeats 2000000 in
theorem r3_physical_third_list (s : Fin 39) :
    (r3PhysicalRows s).map R3Desc.third = r3ThirdReceipt s := by
  fin_cases s <;> decide +kernel

theorem r3_third_eq_physical (s : Fin 39) (j : Fin 26) :
    r3Third s j = r3PhysicalThird s j := by
  apply Fin.ext
  rw [r3_third_mark_receipt]
  let h : j.val<(r3PhysicalRows s).length :=
    Nat.lt_of_lt_of_eq j.isLt (r3PhysicalChecks s).1.symm
  have hm : j.val<((r3PhysicalRows s).map R3Desc.third).length := by
    simpa only [List.length_map] using h
  have he := r3_physical_third_list s
  have hr : j.val<(r3ThirdReceipt s).length := he ▸ hm
  change (r3ThirdReceipt s)[j.val]! = ((r3PhysicalRows s)[j.val]'h).third
  exact (getElem!_pos (r3ThirdReceipt s) j.val hr).trans
    (((List.getElem_of_eq he hm).symm).trans (List.getElem_map _))

theorem r3_physical_third_of_full
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (hfull : ∀ t : Exterior roster next 3, vecMul (z t.val) G=axis (thirdAssigned 3 t.val))
    (s : Fin 39) (j : Fin 26) : vecMul (z (r3PhysicalThird s j)) G=axis s := by
  rw [← r3_third_eq_physical]
  exact r3_third_of_full z G hfull s j

#print axioms r3_third_eq_physical
#print axioms r3_physical_third_of_full
end
end RectangularH3.SmallWide.Split174
