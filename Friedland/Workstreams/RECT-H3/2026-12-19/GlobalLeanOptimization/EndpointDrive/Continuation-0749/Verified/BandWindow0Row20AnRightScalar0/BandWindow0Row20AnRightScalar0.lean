import BandWindow0Row20AnChunk30
import BandWindow0Row20AnChunk31
import BandWindow0Row20AnChunk32
import BandWindow0Row20AnChunk33
import BandWindow0Row20AnChunk34
import BandWindow0Row20AnChunk35
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators
theorem win0_row20AnRight0 : (win0A * win0N) 20 (3 : Fin 6) = 0 := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp (finProdFinEquiv : Fin 6 × Fin 5 ≃ Fin 30),
    Fintype.sum_prod_type]
  let C : Fin 6 → ZMod 1009 := ![702, 847, 207, 476, 991, 813]
  have hc (b : Fin 6) :
      (∑ k : Fin 5, win0A 20 (finProdFinEquiv (b,k)) *
        win0N (finProdFinEquiv (b,k)) 3) = C b := by
    fin_cases b
    · exact win0_row20AnChunk30
    · exact win0_row20AnChunk31
    · exact win0_row20AnChunk32
    · exact win0_row20AnChunk33
    · exact win0_row20AnChunk34
    · exact win0_row20AnChunk35
  rw [Finset.sum_congr rfl (fun b _ => hc b)]
  decide +kernel
#print axioms win0_row20AnRight0
end RectangularH3.LowDeficit.BAND
