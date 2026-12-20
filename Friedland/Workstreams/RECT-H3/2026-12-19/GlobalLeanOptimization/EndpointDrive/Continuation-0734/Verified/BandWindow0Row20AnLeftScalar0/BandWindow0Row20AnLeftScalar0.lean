import BandWindow0Row20AnChunk00
import BandWindow0Row20AnChunk01
import BandWindow0Row20AnChunk02
import BandWindow0Row20AnChunk03
import BandWindow0Row20AnChunk04
import BandWindow0Row20AnChunk05
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators
theorem win0_row20AnLeft0 : (win0A * win0N) 20 (0 : Fin 6) = 0 := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp (finProdFinEquiv : Fin 6 × Fin 5 ≃ Fin 30),
    Fintype.sum_prod_type]
  let C : Fin 6 → ZMod 1009 := ![817, 181, 202, 440, 378, 0]
  have hc (b : Fin 6) :
      (∑ k : Fin 5, win0A 20 (finProdFinEquiv (b,k)) *
        win0N (finProdFinEquiv (b,k)) 0) = C b := by
    fin_cases b
    · exact win0_row20AnChunk00
    · exact win0_row20AnChunk01
    · exact win0_row20AnChunk02
    · exact win0_row20AnChunk03
    · exact win0_row20AnChunk04
    · exact win0_row20AnChunk05
  rw [Finset.sum_congr rfl (fun b _ => hc b)]
  decide +kernel
#print axioms win0_row20AnLeft0
end RectangularH3.LowDeficit.BAND
