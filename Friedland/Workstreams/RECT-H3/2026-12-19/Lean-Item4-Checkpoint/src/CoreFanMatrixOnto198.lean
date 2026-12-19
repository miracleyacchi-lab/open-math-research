import Mathlib.Data.Complex.Basic
import CoreFanProductKernel196
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The finite matrix hypothesis already used to choose the common
slots is exactly the row-span surjectivity used in record assembly. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix
open scoped BigOperators

theorem coreFan_selected_rows_onto198 {p h B : ℕ} {Q : Type*}
    [Fintype Q] [DecidableEq Q] (M : Fin p → Matrix Q (Fin B) ℂ) (core : Fin h ↪ Fin p)
    (onto : Function.Surjective
      (Matrix.mulVec (Matrix.of (fun j (v : Fin h × Fin B) => M (core v.1) j v.2)))) :
    Function.Surjective (fun v : Fin h → Fin B → ℂ => ∑ i, (M (core i)).mulVecLin (v i)) := by
  intro y
  obtain ⟨x,hx⟩ := onto y
  refine ⟨fun i b => x (i,b),?_⟩
  rw [←hx]
  funext q
  simp only [Finset.sum_apply,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
    Matrix.of_apply,Fintype.sum_prod_type]

#print axioms coreFan_selected_rows_onto198
end RectangularH3.FortyEight.SmallWide
