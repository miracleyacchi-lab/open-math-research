import SplitReceiver9Third180
import SplitR9PhysicalData180

namespace RectangularH3.SmallWide.Split180
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
noncomputable section

set_option maxHeartbeats 2000000 in
theorem r9_physical_third_list (s : Fin 39) :
    (r9PhysicalRows s).map R9Desc.third = r9ThirdReceipt s := by
  fin_cases s <;> decide +kernel

theorem r9_third_eq_physical (s : Fin 39) (j : Fin 26) :
    r9Third s j = r9PhysicalThird s j := by
  apply Fin.ext
  rw [r9_third_mark_receipt]
  let h : j.val<(r9PhysicalRows s).length :=
    Nat.lt_of_lt_of_eq j.isLt (r9PhysicalChecks s).1.symm
  have hm : j.val<((r9PhysicalRows s).map R9Desc.third).length := by
    simpa only [List.length_map] using h
  have he := r9_physical_third_list s
  have hr : j.val<(r9ThirdReceipt s).length := he ▸ hm
  change (r9ThirdReceipt s)[j.val]! = ((r9PhysicalRows s)[j.val]'h).third
  exact (getElem!_pos (r9ThirdReceipt s) j.val hr).trans
    (((List.getElem_of_eq he hm).symm).trans (List.getElem_map _))

theorem r9_physical_third_of_full
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (hfull : ∀ t : Exterior roster next 9, vecMul (z t.val) G=axis (thirdAssigned 9 t.val))
    (s : Fin 39) (j : Fin 26) : vecMul (z (r9PhysicalThird s j)) G=axis s := by
  rw [← r9_third_eq_physical]
  exact r9_third_of_full z G hfull s j

#print axioms r9_third_eq_physical
#print axioms r9_physical_third_of_full
end
end RectangularH3.SmallWide.Split180
