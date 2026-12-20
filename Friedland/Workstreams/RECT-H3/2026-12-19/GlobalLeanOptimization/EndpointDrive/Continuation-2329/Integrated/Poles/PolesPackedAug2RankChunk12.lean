import PolesSixBySeven
import PolesPackedAug2RankBase
import Lean.Elab.Tactic.Omega
namespace RectH3.Generated.Poles_Reserve
open Matrix RectangularH3.FiveCorePoles RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 25000000
def aug2Row12 (i : Fin 4) : Fin 42 := ⟨12+i.val,by omega⟩
theorem aug2Check0_12 (i : Fin 4) : pack radix (List.ofFn (fun j => (aug2ExactMinor (aug2Row12 i) j).val)) = aug2Pack (aug2Row12 i) := by
  fin_cases i <;> decide +kernel
#print axioms aug2Check0_12
theorem aug2Check1_12 (i : Fin 4) : ∀ j : Fin 42, (if (aug2Row12 i)=j then 1 else 0) + 1009 * aug2Carry (aug2Row12 i) j < radix := by
  fin_cases i <;> decide +kernel
#print axioms aug2Check1_12
def aug2Partial12Data : Array ℕ := #[0,0,0,0,39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806627990306816,0,0,0,0,0,169230328010303641331690318856389386196071598838855992136870091590247882556495704531248437872567112920983350278405979725889536,0,726838724295606890549323807888004534353641360687318060281490199180639288113397923326191050713763565560762521606266177933534601628614656,0,0,0,0,0,0,0,0,0,3121748550315992231381597229793166305748598142664971150859156959625371738819765620120306103063491971159826931121406622895447975679288285306290176,0]
def aug2Partial12 (r : Fin 4) (q : Fin 6) : ℕ := aug2Partial12Data.getD (6*r.val+q.val) 0
theorem aug2Partial12Eq (i : Fin 4) (q : Fin 6) :
    (∑ j : Fin 7, (aug2RankInv (aug2Row12 i) (sixBySeven q j)).val *
                  aug2Pack (sixBySeven q j)) = aug2Partial12 i q := by
  fin_cases i <;> fin_cases q <;> decide +kernel
#print axioms aug2Partial12Eq
theorem aug2Check2_12 (i : Fin 4) : (∑ k : Fin 42, (aug2RankInv (aug2Row12 i) k).val * aug2Pack k) = radix^((aug2Row12 i)).val + 1009 * pack radix (List.ofFn (aug2Carry (aug2Row12 i))) := by
  rw [sum_six_by_seven, Finset.sum_congr rfl (fun q _ => aug2Partial12Eq i q)]
  fin_cases i <;> decide +kernel
#print axioms aug2Check2_12
end RectH3.Generated.Poles_Reserve
