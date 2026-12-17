import SecondTailFactorData145
import SecondLiteralTail145
import Mathlib.Algebra.BigOperators.Fin

namespace RectangularH3.Second.TailNumeric145
open Matrix
open scoped BigOperators

def PF : Matrix (Fin 11) (Fin 44) (ZMod 1009) := fun i k => (pN i k : ZMod 1009)
def HF : Matrix (Fin 44) (Fin 11) (ZMod 1009) := fun k j => (hN k j : ZMod 1009)

private theorem dotN_cast (i j : Fin 11) :
    (dotN i j : ZMod 1009) = (PF * HF) i j := by
  simp only [dotN, List.sum_ofFn, Nat.cast_sum, Matrix.mul_apply, PF, HF, Nat.cast_mul]

private theorem literalEntry (i j : Fin 11) :
    (mN i j : ZMod 1009) = packedView last181Packed i j := by
  let M : Matrix (Fin 11) (Fin 11) (ZMod 1009) :=
    Matrix.of (fun u v => (mN u v : ZMod 1009))
  have h : packedView last181Packed = M := calc
    packedView last181Packed = packedView (packMat M) := rfl
    _ = M := packedView_packMat M
  exact congrArg (fun C : Matrix (Fin 11) (Fin 11) (ZMod 1009) => C i j) h.symm

/-- Exact multiplication of the two frozen numeric tables, in the same
field and coordinates as the already-verified literal kernel witness. -/
theorem product_is_literal : PF * HF = packedView last181Packed := by
  ext i j
  have h := congrArg (fun n : Nat => (n : ZMod 1009)) (entry i j)
  rw [ZMod.natCast_mod, dotN_cast, literalEntry] at h
  exact h

#print axioms product_is_literal
end RectangularH3.Second.TailNumeric145
