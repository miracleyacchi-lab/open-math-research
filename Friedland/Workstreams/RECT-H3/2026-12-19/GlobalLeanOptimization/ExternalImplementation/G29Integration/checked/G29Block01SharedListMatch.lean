import G29Block01SharedSmallRows
import G29Block01SharedNumericList

namespace RectangularH3.External.G29
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def sharedEvalX01 (k : Fin 2) (b : Bool) : List Nat :=
  if k.val = 0 then (if b then xFactors01 else xFactors00)
  else (if b then xFactors11 else xFactors10)
def sharedEvalY01 (k : Fin 2) (b : Bool) : List Nat :=
  if k.val = 0 then (if b then yFactors01 else yFactors00)
  else (if b then yFactors11 else yFactors10)
def sharedEvalQ01 (k : Fin 2) : List (List Nat) :=
  if k.val = 0 then qMatrixList0 else qMatrixList1

theorem sharedEvalX01_size (k : Fin 2) (b : Bool) :
    (sharedEvalX01 k b).length = 24 := by fin_cases k <;> cases b <;> decide +kernel
theorem sharedEvalY01_size (k : Fin 2) (b : Bool) :
    (sharedEvalY01 k b).length = 46 := by fin_cases k <;> cases b <;> decide +kernel
theorem sharedEvalQ01_size (k : Fin 2) :
    (sharedEvalQ01 k).length = 24 := by fin_cases k <;> decide +kernel
theorem sharedEvalQ01_row_size (k : Fin 2) (i : Fin 24) :
    ((sharedEvalQ01 k)[i.val]!).length = 46 := by
  fin_cases k <;> revert i <;> decide +kernel

theorem sharedEvalX01_match (k : Fin 2) (b : Bool) (i : Fin 24) :
    sharedXFast01 k b i = ((sharedEvalX01 k b)[i.val]! : Nat) := by
  fin_cases k <;> cases b <;> revert i <;> decide +kernel
theorem sharedEvalY01_match (k : Fin 2) (b : Bool) (j : Fin 46) :
    sharedYFast01 k (!b) j = ((sharedEvalY01 k b)[j.val]! : Nat) := by
  fin_cases k <;> cases b <;> revert j <;> decide +kernel

#print axioms sharedEvalX01_match
#print axioms sharedEvalY01_match
end RectangularH3.External.G29
