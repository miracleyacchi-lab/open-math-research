import X2CotypeForcedNativeKernel1444
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.X2
open Matrix Module LinearMap Submodule

/-- On the same chart, the actual source determinant and full column
rank imply that the physical dimension of the marked head is exactly
the cotype dimension of the true neighboring intersection. -/
theorem x2_cotype_native_rank_dim1858 {K F N A : Type*} [Field K]
    [Fintype F] [DecidableEq F] [Fintype N] [Fintype A]
    (S : Matrix F F K) (J : Matrix N F K) (Own Next : Submodule K (N → K))
    (i : A ↪ F) (hS : S.det ≠ 0)
    (hJ : Function.Injective J.mulVec)
    (hr : LinearMap.range J.mulVecLin ≤ Own)
    (hd : finrank K Own = Fintype.card F)
    (hPair : Own ⊔ Next = ⊤)
    (hHead : Fintype.card A = Fintype.card F + finrank K Next - Fintype.card N) :
    finrank K (Submodule.span K (Set.range fun a => S.col (i a))) =
      finrank K (LinearMap.range J.mulVecLin ⊓ Next : Submodule K (N → K)) := by
  have hLI : LinearIndependent K (fun a => S.col (i a)) :=
    (Matrix.linearIndependent_cols_of_det_ne_zero hS).comp i i.injective
  have hjf : finrank K (LinearMap.range J.mulVecLin) = Fintype.card F :=
    (LinearMap.finrank_range_of_inj (f:=J.mulVecLin) hJ).trans (Module.finrank_fintype_fun_eq_card K)
  have hOwn : LinearMap.range J.mulVecLin = Own :=
    Submodule.eq_of_le_of_finrank_le hr (hd.trans hjf.symm).le
  rw [finrank_span_eq_card hLI,hOwn,hHead]
  have he := Submodule.finrank_sup_add_finrank_inf_eq Own Next
  rw [hPair,finrank_top,Module.finrank_fintype_fun_eq_card,hd] at he
  omega

#print axioms x2_cotype_native_rank_dim1858
end RectangularH3.X2
