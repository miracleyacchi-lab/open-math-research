import BandWindow0Row20AnChunk10
import BandWindow0Row20AnChunk11
import BandWindow0Row20AnChunk12
import BandWindow0Row20AnChunk13
import BandWindow0Row20AnChunk14
import BandWindow0Row20AnChunk15
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators
theorem win0_row20AnLeft1 : (win0A * win0N) 20 (1 : Fin 6) = 0 := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp (finProdFinEquiv : Fin 6 × Fin 5 ≃ Fin 30),
    Fintype.sum_prod_type]
  let C : Fin 6 → ZMod 1009 := ![840, 743, 654, 398, 892, 509]
  have hc (b : Fin 6) :
      (∑ k : Fin 5, win0A 20 (finProdFinEquiv (b,k)) *
        win0N (finProdFinEquiv (b,k)) 1) = C b := by
    fin_cases b
    · exact win0_row20AnChunk10
    · exact win0_row20AnChunk11
    · exact win0_row20AnChunk12
    · exact win0_row20AnChunk13
    · exact win0_row20AnChunk14
    · exact win0_row20AnChunk15
  rw [Finset.sum_congr rfl (fun b _ => hc b)]
  decide +kernel
#print axioms win0_row20AnLeft1
end RectangularH3.LowDeficit.BAND
