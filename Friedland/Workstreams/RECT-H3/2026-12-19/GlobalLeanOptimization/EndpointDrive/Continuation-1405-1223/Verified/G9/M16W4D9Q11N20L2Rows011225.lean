import M16W4D9Q11N20L2Rows011225A
import M16W4D9Q11N20L2Rows011225B
namespace RectangularH3.M16W4D9Q11N20L21225
open FastBinary
open Binary (factor accum index)
open SparseTangentPacked2033
open MaskedPeriod1140
set_option maxRecDepth 4000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem rows01 (j : Fin 65) :
    checkRow ⟨65+j.val,by have := j.isLt; omega⟩=true := by
  have hj:=j.isLt
  by_cases h : j.val<32
  · let t : Fin 32 := ⟨j.val,h⟩
    have ht : (⟨65+t.val,by have := t.isLt; omega⟩ : Fin 180) =
        ⟨65+j.val,by omega⟩ := by rfl
    rw [←ht]
    exact rows01a t
  · let t : Fin 33 := ⟨j.val-32,by omega⟩
    have ht : (⟨97+t.val,by have := t.isLt; omega⟩ : Fin 180) =
        ⟨65+j.val,by omega⟩ := by apply Fin.ext; dsimp [t]; omega
    rw [←ht]
    exact rows01b t
#print axioms rows01
end RectangularH3.M16W4D9Q11N20L21225
