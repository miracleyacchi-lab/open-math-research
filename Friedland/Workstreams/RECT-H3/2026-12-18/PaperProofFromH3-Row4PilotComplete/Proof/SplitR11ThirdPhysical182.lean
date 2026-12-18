import SplitReceiver11Third182
import SplitR11PhysicalData182

namespace RectangularH3.SmallWide.Split182
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
noncomputable section

set_option maxHeartbeats 2000000 in
theorem r11_physical_third_list (s : Fin 39) :
    (r11PhysicalRows s).map R11Desc.third = r11ThirdReceipt s := by
  fin_cases s <;> decide +kernel

theorem r11_third_eq_physical (s : Fin 39) (j : Fin 26) :
    r11Third s j = r11PhysicalThird s j := by
  apply Fin.ext
  rw [r11_third_mark_receipt]
  let h : j.val<(r11PhysicalRows s).length :=
    Nat.lt_of_lt_of_eq j.isLt (r11PhysicalChecks s).1.symm
  have hm : j.val<((r11PhysicalRows s).map R11Desc.third).length := by
    simpa only [List.length_map] using h
  have he := r11_physical_third_list s
  have hr : j.val<(r11ThirdReceipt s).length := he ▸ hm
  change (r11ThirdReceipt s)[j.val]! = ((r11PhysicalRows s)[j.val]'h).third
  exact (getElem!_pos (r11ThirdReceipt s) j.val hr).trans
    (((List.getElem_of_eq he hm).symm).trans (List.getElem_map _))

theorem r11_physical_third_of_full
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (hfull : ∀ t : Exterior roster next 11, vecMul (z t.val) G=axis (thirdAssigned 11 t.val))
    (s : Fin 39) (j : Fin 26) : vecMul (z (r11PhysicalThird s j)) G=axis s := by
  rw [← r11_third_eq_physical]
  exact r11_third_of_full z G hfull s j

#print axioms r11_third_eq_physical
#print axioms r11_physical_third_of_full
end
end RectangularH3.SmallWide.Split182
