import SmallWideCoreBulkTransfer157

namespace RectangularH3.FortyEight.SmallWide
open Matrix Module
noncomputable section

theorem kernel_from_modular_frame157 {K : Type*} [Field K]
    {I N V : Type*} [Fintype I] [Fintype N] [Fintype V]
    (A : Matrix I N K) (J : Matrix N V K)
    (hC : Fintype.card I + Fintype.card V = Fintype.card N)
    (hA : Function.Surjective A.mulVec) (hJ : Function.Injective J.mulVec)
    (hAJ : A*J=0) :
    ∀ v ∈ LinearMap.ker A.mulVecLin, ∃ u, J.mulVec u = v := by
  have hSub : LinearMap.range J.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨u,rfl⟩
    apply LinearMap.mem_ker.mpr
    change A.mulVec (J.mulVec u) = 0
    rw [Matrix.mulVec_mulVec,hAJ,Matrix.zero_mulVec]
  have hDim := A.mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hA, finrank_top] at hDim
  have hJD := LinearMap.finrank_range_of_inj (f := J.mulVecLin) hJ
  simp only [Module.finrank_fintype_fun_eq_card] at hDim hJD
  have hEq := Submodule.eq_of_le_of_finrank_le hSub (by omega)
  intro v hv
  rw [← hEq] at hv
  exact LinearMap.mem_range.mp hv

theorem injective_of_modular_minor_inverse157 {K : Type*} [Field K]
    {I N S : Type*} [Fintype I] [Fintype N] [Fintype S] [DecidableEq N]
    (A : Matrix I N K) (r : S → I) (B : Matrix N S K)
    (h : B * A.submatrix r id = 1) : Function.Injective A.mulVec := by
  intro u v he
  have hh : (A.submatrix r id).mulVec u = (A.submatrix r id).mulVec v :=
    congrArg (fun w => w ∘ r) he
  have hB := congrArg (fun w => B.mulVec w) hh
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,h,Matrix.one_mulVec,Matrix.one_mulVec] at hB
  exact hB

#print axioms kernel_from_modular_frame157
#print axioms injective_of_modular_minor_inverse157
end
end RectangularH3.FortyEight.SmallWide
