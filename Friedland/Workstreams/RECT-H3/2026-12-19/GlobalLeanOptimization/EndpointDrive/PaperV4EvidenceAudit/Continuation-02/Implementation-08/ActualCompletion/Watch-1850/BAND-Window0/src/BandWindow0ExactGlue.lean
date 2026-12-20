import BandWindow0ExactData
import BandLiteralWindowProduct
import Mathlib.Logic.Equiv.Fin.Basic

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def win0Split : Fin 24 ⊕ Fin 6 ≃ Fin 30 := finSumFinEquiv

set_option maxRecDepth 12000 in
theorem win0_free_literal :
    win0N.submatrix (fun f => win0Split (.inr f)) id =
      (1 : Matrix (Fin 6) (Fin 6) (ZMod 1009)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- First archived window, not pair stage. Equality to the literal
retained C*W is a separate input, not inferred from matching ranks. -/
theorem win0_exact_of_receipts
    (hN : win0A*win0N=0)
    (hL : (win0L*win0A).submatrix id (fun p => win0Split (.inl p))=1)
    (M : Matrix (Fin 24) (Fin 30) (ZMod 1009)) (hM : M=win0A)
    (v : Fin 30 → ZMod 1009) (hv : M.mulVec v=0) :
    win0N.mulVec (fun f => v (win0Split (.inr f)))=v := by
  subst M
  exact exact_of_free_and_pivot win0A win0N win0L win0Split
    hN win0_free_literal hL v hv

#print axioms win0_exact_of_receipts
end RectangularH3.LowDeficit.BAND
