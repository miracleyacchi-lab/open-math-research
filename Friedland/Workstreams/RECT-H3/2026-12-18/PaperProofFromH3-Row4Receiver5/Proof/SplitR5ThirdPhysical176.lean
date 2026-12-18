import SplitReceiver5Third176
import SplitR5PhysicalData176

namespace RectangularH3.SmallWide.Split176
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
noncomputable section

set_option maxHeartbeats 2000000 in
theorem r5_physical_third_list (s : Fin 39) :
    (r5PhysicalRows s).map R5Desc.third = r5ThirdReceipt s := by
  fin_cases s <;> decide +kernel

theorem r5_third_eq_physical (s : Fin 39) (j : Fin 26) :
    r5Third s j = r5PhysicalThird s j := by
  apply Fin.ext
  rw [r5_third_mark_receipt]
  let h : j.val<(r5PhysicalRows s).length :=
    Nat.lt_of_lt_of_eq j.isLt (r5PhysicalChecks s).1.symm
  have hm : j.val<((r5PhysicalRows s).map R5Desc.third).length := by
    simpa only [List.length_map] using h
  have he := r5_physical_third_list s
  have hr : j.val<(r5ThirdReceipt s).length := he ▸ hm
  change (r5ThirdReceipt s)[j.val]! = ((r5PhysicalRows s)[j.val]'h).third
  exact (getElem!_pos (r5ThirdReceipt s) j.val hr).trans
    (((List.getElem_of_eq he hm).symm).trans (List.getElem_map _))

theorem r5_physical_third_of_full
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (hfull : ∀ t : Exterior roster next 5, vecMul (z t.val) G=axis (thirdAssigned 5 t.val))
    (s : Fin 39) (j : Fin 26) : vecMul (z (r5PhysicalThird s j)) G=axis s := by
  rw [← r5_third_eq_physical]
  exact r5_third_of_full z G hfull s j

#print axioms r5_third_eq_physical
#print axioms r5_physical_third_of_full
end
end RectangularH3.SmallWide.Split176
