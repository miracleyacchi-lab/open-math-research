import BandWindow0Row20AnChunk20
import BandWindow0Row20AnChunk21
import BandWindow0Row20AnChunk22
import BandWindow0Row20AnChunk23
import BandWindow0Row20AnChunk24
import BandWindow0Row20AnChunk25
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators
theorem win0_row20AnLeft2 : (win0A * win0N) 20 (2 : Fin 6) = 0 := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp (finProdFinEquiv : Fin 6 × Fin 5 ≃ Fin 30),
    Fintype.sum_prod_type]
  let C : Fin 6 → ZMod 1009 := ![120, 19, 437, 798, 646, 1007]
  have hc (b : Fin 6) :
      (∑ k : Fin 5, win0A 20 (finProdFinEquiv (b,k)) *
        win0N (finProdFinEquiv (b,k)) 2) = C b := by
    fin_cases b
    · exact win0_row20AnChunk20
    · exact win0_row20AnChunk21
    · exact win0_row20AnChunk22
    · exact win0_row20AnChunk23
    · exact win0_row20AnChunk24
    · exact win0_row20AnChunk25
  rw [Finset.sum_congr rfl (fun b _ => hc b)]
  decide +kernel
#print axioms win0_row20AnLeft2
end RectangularH3.LowDeficit.BAND
