import SplitReceiver12Third183
import SplitR12PhysicalData183

namespace RectangularH3.SmallWide.Split183
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
noncomputable section

set_option maxHeartbeats 2000000 in
theorem r12_physical_third_list (s : Fin 39) :
    (r12PhysicalRows s).map R12Desc.third = r12ThirdReceipt s := by
  fin_cases s <;> decide +kernel

theorem r12_third_eq_physical (s : Fin 39) (j : Fin 27) :
    r12Third s j = r12PhysicalThird s j := by
  apply Fin.ext
  rw [r12_third_mark_receipt]
  let h : j.val<(r12PhysicalRows s).length :=
    Nat.lt_of_lt_of_eq j.isLt (r12PhysicalChecks s).1.symm
  have hm : j.val<((r12PhysicalRows s).map R12Desc.third).length := by
    simpa only [List.length_map] using h
  have he := r12_physical_third_list s
  have hr : j.val<(r12ThirdReceipt s).length := he ▸ hm
  change (r12ThirdReceipt s)[j.val]! = ((r12PhysicalRows s)[j.val]'h).third
  exact (getElem!_pos (r12ThirdReceipt s) j.val hr).trans
    (((List.getElem_of_eq he hm).symm).trans (List.getElem_map _))

theorem r12_physical_third_of_full
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (hfull : ∀ t : Exterior roster next 12, vecMul (z t.val) G=axis (thirdAssigned 12 t.val))
    (s : Fin 39) (j : Fin 27) : vecMul (z (r12PhysicalThird s j)) G=axis s := by
  rw [← r12_third_eq_physical]
  exact r12_third_of_full z G hfull s j

#print axioms r12_third_eq_physical
#print axioms r12_physical_third_of_full
end
end RectangularH3.SmallWide.Split183
