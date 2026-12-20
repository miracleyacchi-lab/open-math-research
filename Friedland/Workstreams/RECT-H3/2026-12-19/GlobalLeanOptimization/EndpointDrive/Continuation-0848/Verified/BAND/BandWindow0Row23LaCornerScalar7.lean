import BandWindow0Row23LaChunk70
import BandWindow0Row23LaChunk71
import BandWindow0Row23LaChunk72
import BandWindow0Row23LaChunk73
import BandWindow0Row23LaChunk74
import BandWindow0Row23LaChunk75
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators
theorem win0_row23LaCornerScalar7 : (win0L * win0A) 23 (22 : Fin 30) = 0 := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp (finProdFinEquiv : Fin 6 × Fin 4 ≃ Fin 24),
    Fintype.sum_prod_type]
  let C : Fin 6 → ZMod 1009 := ![968, 270, 484, 530, 733, 42]
  have hc (b : Fin 6) :
      (∑ k : Fin 4, win0L 23 (finProdFinEquiv (b,k)) *
        win0A (finProdFinEquiv (b,k)) 22) = C b := by
    fin_cases b
    · exact win0_row23LaChunk70
    · exact win0_row23LaChunk71
    · exact win0_row23LaChunk72
    · exact win0_row23LaChunk73
    · exact win0_row23LaChunk74
    · exact win0_row23LaChunk75
  rw [Finset.sum_congr rfl (fun b _ => hc b)]
  decide +kernel
#print axioms win0_row23LaCornerScalar7
end RectangularH3.LowDeficit.BAND
