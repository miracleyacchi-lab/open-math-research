import SplitReceiver13Third184
import SplitR13PhysicalData184

namespace RectangularH3.SmallWide.Split184
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
noncomputable section

set_option maxHeartbeats 2000000 in
theorem r13_physical_third_list (s : Fin 39) :
    (r13PhysicalRows s).map R13Desc.third = r13ThirdReceipt s := by
  fin_cases s <;> decide +kernel

theorem r13_third_eq_physical (s : Fin 39) (j : Fin 26) :
    r13Third s j = r13PhysicalThird s j := by
  apply Fin.ext
  rw [r13_third_mark_receipt]
  let h : j.val<(r13PhysicalRows s).length :=
    Nat.lt_of_lt_of_eq j.isLt (r13PhysicalChecks s).1.symm
  have hm : j.val<((r13PhysicalRows s).map R13Desc.third).length := by
    simpa only [List.length_map] using h
  have he := r13_physical_third_list s
  have hr : j.val<(r13ThirdReceipt s).length := he ▸ hm
  change (r13ThirdReceipt s)[j.val]! = ((r13PhysicalRows s)[j.val]'h).third
  exact (getElem!_pos (r13ThirdReceipt s) j.val hr).trans
    (((List.getElem_of_eq he hm).symm).trans (List.getElem_map _))

theorem r13_physical_third_of_full
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (hfull : ∀ t : Exterior roster next 13, vecMul (z t.val) G=axis (thirdAssigned 13 t.val))
    (s : Fin 39) (j : Fin 26) : vecMul (z (r13PhysicalThird s j)) G=axis s := by
  rw [← r13_third_eq_physical]
  exact r13_third_of_full z G hfull s j

#print axioms r13_third_eq_physical
#print axioms r13_physical_third_of_full
end
end RectangularH3.SmallWide.Split184
