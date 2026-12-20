import BandWindow0Row20AnChunk50
import BandWindow0Row20AnChunk51
import BandWindow0Row20AnChunk52
import BandWindow0Row20AnChunk53
import BandWindow0Row20AnChunk54
import BandWindow0Row20AnChunk55
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators
theorem win0_row20AnRight2 : (win0A * win0N) 20 (5 : Fin 6) = 0 := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp (finProdFinEquiv : Fin 6 × Fin 5 ≃ Fin 30),
    Fintype.sum_prod_type]
  let C : Fin 6 → ZMod 1009 := ![607, 113, 175, 345, 478, 300]
  have hc (b : Fin 6) :
      (∑ k : Fin 5, win0A 20 (finProdFinEquiv (b,k)) *
        win0N (finProdFinEquiv (b,k)) 5) = C b := by
    fin_cases b
    · exact win0_row20AnChunk50
    · exact win0_row20AnChunk51
    · exact win0_row20AnChunk52
    · exact win0_row20AnChunk53
    · exact win0_row20AnChunk54
    · exact win0_row20AnChunk55
  rw [Finset.sum_congr rfl (fun b _ => hc b)]
  decide +kernel
#print axioms win0_row20AnRight2
end RectangularH3.LowDeficit.BAND
