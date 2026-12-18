import CoreFanPackedMinor200
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.FortyEight.SmallWide
open Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- A bounded packed inverse test proves injectivity of the *actual*
ordered coefficient matrix after a separate literal row readback. -/
theorem core_packed_injective200 {I N : Type*} [Fintype N]
    {m : ℕ} (A : Matrix I N (ZMod 1009)) (pick : Fin m → I) (col : Fin m ≃ N)
    (P B : CorePacked200)
    (readback : A.submatrix pick col = P.matrix)
    (verify : ∀ i j : Fin m, corePackedMul200 m B P i.val j.val=if i=j then 1 else 0) :
    Function.Injective A.mulVec := by
  have hB : B.matrix * A.submatrix pick col = 1 := by
    rw [readback]
    exact core_packed_inverse200 B P verify
  intro u v eq
  have e (z : N → ZMod 1009) :
      (A.submatrix pick col).mulVec (z ∘ col) = A.mulVec z ∘ pick := by
    rw [Matrix.submatrix_mulVec_equiv]
    simp only [Function.comp_def,Equiv.apply_symm_apply]
  have hv := congrArg (fun w => (B.matrix : Matrix (Fin m) (Fin m) (ZMod 1009)).mulVec (w ∘ pick)) eq
  rw [←e u,←e v,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hB,
      Matrix.one_mulVec,Matrix.one_mulVec] at hv
  funext j
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using congrFun hv (col.symm j)

#print axioms core_packed_injective200
end RectangularH3.FortyEight.SmallWide
