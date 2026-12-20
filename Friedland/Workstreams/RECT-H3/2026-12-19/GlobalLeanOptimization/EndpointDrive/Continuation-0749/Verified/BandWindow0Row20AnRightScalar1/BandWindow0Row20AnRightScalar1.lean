import BandWindow0Row20AnChunk40
import BandWindow0Row20AnChunk41
import BandWindow0Row20AnChunk42
import BandWindow0Row20AnChunk43
import BandWindow0Row20AnChunk44
import BandWindow0Row20AnChunk45
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators
theorem win0_row20AnRight1 : (win0A * win0N) 20 (4 : Fin 6) = 0 := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp (finProdFinEquiv : Fin 6 × Fin 5 ≃ Fin 30),
    Fintype.sum_prod_type]
  let C : Fin 6 → ZMod 1009 := ![664, 901, 167, 561, 934, 809]
  have hc (b : Fin 6) :
      (∑ k : Fin 5, win0A 20 (finProdFinEquiv (b,k)) *
        win0N (finProdFinEquiv (b,k)) 4) = C b := by
    fin_cases b
    · exact win0_row20AnChunk40
    · exact win0_row20AnChunk41
    · exact win0_row20AnChunk42
    · exact win0_row20AnChunk43
    · exact win0_row20AnChunk44
    · exact win0_row20AnChunk45
  rw [Finset.sum_congr rfl (fun b _ => hc b)]
  decide +kernel
#print axioms win0_row20AnRight1
end RectangularH3.LowDeficit.BAND
