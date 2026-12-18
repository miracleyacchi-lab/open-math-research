import SplitReceiver10Third181
import SplitR10PhysicalData181

namespace RectangularH3.SmallWide.Split181
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
noncomputable section

set_option maxHeartbeats 2000000 in
theorem r10_physical_third_list (s : Fin 39) :
    (r10PhysicalRows s).map R10Desc.third = r10ThirdReceipt s := by
  fin_cases s <;> decide +kernel

theorem r10_third_eq_physical (s : Fin 39) (j : Fin 27) :
    r10Third s j = r10PhysicalThird s j := by
  apply Fin.ext
  rw [r10_third_mark_receipt]
  let h : j.val<(r10PhysicalRows s).length :=
    Nat.lt_of_lt_of_eq j.isLt (r10PhysicalChecks s).1.symm
  have hm : j.val<((r10PhysicalRows s).map R10Desc.third).length := by
    simpa only [List.length_map] using h
  have he := r10_physical_third_list s
  have hr : j.val<(r10ThirdReceipt s).length := he ▸ hm
  change (r10ThirdReceipt s)[j.val]! = ((r10PhysicalRows s)[j.val]'h).third
  exact (getElem!_pos (r10ThirdReceipt s) j.val hr).trans
    (((List.getElem_of_eq he hm).symm).trans (List.getElem_map _))

theorem r10_physical_third_of_full
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (hfull : ∀ t : Exterior roster next 10, vecMul (z t.val) G=axis (thirdAssigned 10 t.val))
    (s : Fin 39) (j : Fin 27) : vecMul (z (r10PhysicalThird s j)) G=axis s := by
  rw [← r10_third_eq_physical]
  exact r10_third_of_full z G hfull s j

#print axioms r10_third_eq_physical
#print axioms r10_physical_third_of_full
end
end RectangularH3.SmallWide.Split181
