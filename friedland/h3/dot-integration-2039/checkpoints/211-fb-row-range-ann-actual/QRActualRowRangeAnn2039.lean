import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring

namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule
open scoped BigOperators
set_option Elab.async false
/-- Orthogonality of an actual row in the real owner image and a
vector in the corresponding literal transposed kernel. This purely
linear algebra step consumes the independently accepted FB actual
private/shared owner range proofs, avoiding any new raw K unfolding. -/
theorem qrActualRowRangeAnnihilates2039 {E L:Type}
    [Fintype E] [Fintype L]
    (T:Matrix E L ℂ) (row z:E→ℂ)
    (hrow:row∈range T.mulVecLin) (hz:z∈ker T.transpose.mulVecLin):
    ∑e,row e*z e=0 := by
  obtain ⟨x,hx⟩:=hrow
  have hzero:T.transpose.mulVec z=0:=hz
  calc
    _ = ∑e:E,(∑l:L,T e l*x l)*z e := by
      change (∑e:E,row e*z e)=∑e:E,(T.mulVecLin x) e*z e
      rw [hx]
    _ = ∑l:L,x l*(∑e:E,T e l*z e) := by
      simp only [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _hl
      apply Finset.sum_congr rfl
      intro e _he
      ring
    _ = 0 := by
      have vanish(l:L):(∑e:E,T e l*z e)=0:=congrFun hzero l
      simp only [vanish,mul_zero,Finset.sum_const_zero]

#print axioms qrActualRowRangeAnnihilates2039
end RectangularH3.PaperPencil
