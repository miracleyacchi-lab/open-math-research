import SplitReceiver4Third175
import SplitR4PhysicalData175

namespace RectangularH3.SmallWide.Split175
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
noncomputable section

set_option maxHeartbeats 2000000 in
theorem r4_physical_third_list (s : Fin 39) :
    (r4PhysicalRows s).map R4Desc.third = r4ThirdReceipt s := by
  fin_cases s <;> decide +kernel

theorem r4_third_eq_physical (s : Fin 39) (j : Fin 27) :
    r4Third s j = r4PhysicalThird s j := by
  apply Fin.ext
  rw [r4_third_mark_receipt]
  let h : j.val<(r4PhysicalRows s).length :=
    Nat.lt_of_lt_of_eq j.isLt (r4PhysicalChecks s).1.symm
  have hm : j.val<((r4PhysicalRows s).map R4Desc.third).length := by
    simpa only [List.length_map] using h
  have he := r4_physical_third_list s
  have hr : j.val<(r4ThirdReceipt s).length := he ▸ hm
  change (r4ThirdReceipt s)[j.val]! = ((r4PhysicalRows s)[j.val]'h).third
  exact (getElem!_pos (r4ThirdReceipt s) j.val hr).trans
    (((List.getElem_of_eq he hm).symm).trans (List.getElem_map _))

theorem r4_physical_third_of_full
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (hfull : ∀ t : Exterior roster next 4, vecMul (z t.val) G=axis (thirdAssigned 4 t.val))
    (s : Fin 39) (j : Fin 27) : vecMul (z (r4PhysicalThird s j)) G=axis s := by
  rw [← r4_third_eq_physical]
  exact r4_third_of_full z G hfull s j

#print axioms r4_third_eq_physical
#print axioms r4_physical_third_of_full
end
end RectangularH3.SmallWide.Split175
