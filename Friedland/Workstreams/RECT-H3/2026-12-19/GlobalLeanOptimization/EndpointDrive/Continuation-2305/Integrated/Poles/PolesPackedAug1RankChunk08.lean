import PolesSixBySeven
import PolesPackedAug1RankBase
import Lean.Elab.Tactic.Omega
namespace RectH3.Generated.Poles_Reserve
open Matrix RectangularH3.FiveCorePoles RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 25000000
def aug1Row08 (i : Fin 4) : Fin 42 := ⟨8+i.val,by omega⟩
theorem aug1Check0_08 (i : Fin 4) : pack radix (List.ofFn (fun j => (aug1ExactMinor (aug1Row08 i) j).val)) = aug1Pack (aug1Row08 i) := by
  fin_cases i <;> decide +kernel
#print axioms aug1Check0_08
theorem aug1Check1_08 (i : Fin 4) : ∀ j : Fin 42, (if (aug1Row08 i)=j then 1 else 0) + 1009 * aug1Carry (aug1Row08 i) j < radix := by
  fin_cases i <;> decide +kernel
#print axioms aug1Check1_08
def aug1Partial08Data : Array ℕ := #[0,0,0,0,115792089237316195423570985008687907853269984665640564039457584007913129639936,0,0,0,0,0,497323236409786642155382248146820840100456150797347717440463976893159497012533375533056,0,0,0,0,0,2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576,0,0,0,0,0,0,9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218496]
def aug1Partial08 (r : Fin 4) (q : Fin 6) : ℕ := aug1Partial08Data.getD (6*r.val+q.val) 0
theorem aug1Partial08Eq (i : Fin 4) (q : Fin 6) :
    (∑ j : Fin 7, (aug1RankInv (aug1Row08 i) (sixBySeven q j)).val *
                  aug1Pack (sixBySeven q j)) = aug1Partial08 i q := by
  fin_cases i <;> fin_cases q <;> decide +kernel
#print axioms aug1Partial08Eq
theorem aug1Check2_08 (i : Fin 4) : (∑ k : Fin 42, (aug1RankInv (aug1Row08 i) k).val * aug1Pack k) = radix^((aug1Row08 i)).val + 1009 * pack radix (List.ofFn (aug1Carry (aug1Row08 i))) := by
  rw [sum_six_by_seven, Finset.sum_congr rfl (fun q _ => aug1Partial08Eq i q)]
  fin_cases i <;> decide +kernel
#print axioms aug1Check2_08
end RectH3.Generated.Poles_Reserve
