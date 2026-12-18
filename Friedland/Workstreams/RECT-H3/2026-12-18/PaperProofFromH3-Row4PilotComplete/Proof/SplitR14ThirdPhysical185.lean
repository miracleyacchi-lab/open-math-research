import SplitReceiver14Third185
import SplitR14PhysicalData185

namespace RectangularH3.SmallWide.Split185
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
noncomputable section

set_option maxHeartbeats 2000000 in
theorem r14_physical_third_list (s : Fin 38) :
    (r14PhysicalRows s).map R14Desc.third = r14ThirdReceipt s := by
  fin_cases s <;> decide +kernel

theorem r14_third_eq_physical (s : Fin 38) (j : Fin 26) :
    r14Third s j = r14PhysicalThird s j := by
  apply Fin.ext
  rw [r14_third_mark_receipt]
  let h : j.val<(r14PhysicalRows s).length :=
    Nat.lt_of_lt_of_eq j.isLt (r14PhysicalChecks s).1.symm
  have hm : j.val<((r14PhysicalRows s).map R14Desc.third).length := by
    simpa only [List.length_map] using h
  have he := r14_physical_third_list s
  have hr : j.val<(r14ThirdReceipt s).length := he ▸ hm
  change (r14ThirdReceipt s)[j.val]! = ((r14PhysicalRows s)[j.val]'h).third
  exact (getElem!_pos (r14ThirdReceipt s) j.val hr).trans
    (((List.getElem_of_eq he hm).symm).trans (List.getElem_map _))

theorem r14_physical_third_of_full
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 38) ℂ)
    (hfull : ∀ t : Exterior roster next 14, vecMul (z t.val) G=axis (thirdAssigned 14 t.val))
    (s : Fin 38) (j : Fin 26) : vecMul (z (r14PhysicalThird s j)) G=axis s := by
  rw [← r14_third_eq_physical]
  exact r14_third_of_full z G hfull s j

#print axioms r14_third_eq_physical
#print axioms r14_physical_third_of_full
end
end RectangularH3.SmallWide.Split185
