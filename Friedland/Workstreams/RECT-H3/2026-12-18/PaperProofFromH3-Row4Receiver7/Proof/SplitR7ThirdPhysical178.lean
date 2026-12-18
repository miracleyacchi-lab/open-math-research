import SplitReceiver7Third178
import SplitR7PhysicalData178

namespace RectangularH3.SmallWide.Split178
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
noncomputable section

set_option maxHeartbeats 2000000 in
theorem r7_physical_third_list (s : Fin 39) :
    (r7PhysicalRows s).map R7Desc.third = r7ThirdReceipt s := by
  fin_cases s <;> decide +kernel

theorem r7_third_eq_physical (s : Fin 39) (j : Fin 26) :
    r7Third s j = r7PhysicalThird s j := by
  apply Fin.ext
  rw [r7_third_mark_receipt]
  let h : j.val<(r7PhysicalRows s).length :=
    Nat.lt_of_lt_of_eq j.isLt (r7PhysicalChecks s).1.symm
  have hm : j.val<((r7PhysicalRows s).map R7Desc.third).length := by
    simpa only [List.length_map] using h
  have he := r7_physical_third_list s
  have hr : j.val<(r7ThirdReceipt s).length := he ▸ hm
  change (r7ThirdReceipt s)[j.val]! = ((r7PhysicalRows s)[j.val]'h).third
  exact (getElem!_pos (r7ThirdReceipt s) j.val hr).trans
    (((List.getElem_of_eq he hm).symm).trans (List.getElem_map _))

theorem r7_physical_third_of_full
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (hfull : ∀ t : Exterior roster next 7, vecMul (z t.val) G=axis (thirdAssigned 7 t.val))
    (s : Fin 39) (j : Fin 26) : vecMul (z (r7PhysicalThird s j)) G=axis s := by
  rw [← r7_third_eq_physical]
  exact r7_third_of_full z G hfull s j

#print axioms r7_third_eq_physical
#print axioms r7_physical_third_of_full
end
end RectangularH3.SmallWide.Split178
