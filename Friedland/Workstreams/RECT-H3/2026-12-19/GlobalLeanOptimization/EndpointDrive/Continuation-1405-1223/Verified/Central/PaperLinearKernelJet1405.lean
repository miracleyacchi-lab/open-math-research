import PaperMatrixKernelJet1405
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace RectangularH3.PaperPencil
open Module Matrix LinearMap Polynomial

/-- Transport the accepted coordinate kernel jet to the *same*
actual source and target spaces. All fixed linear probes of the
curve have their prescribed first coefficient. -/
theorem paper_linear_kernel_jet1405 {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (A B : V →ₗ[ℂ] W)
    (hMax : ∀ t : ℂ, finrank ℂ (LinearMap.range (A+t • B))≤finrank ℂ (LinearMap.range A))
    (f x : V) (hf : A f=0) (hx : A x+B f=0) :
    ∃ curve : ℂ → V, (∀ t, (A+t • B) (curve t)=0) ∧ curve 0=f ∧
      ∀ l : Dual ℂ V, ∃ q : ℂ[X],
        (∀ t, q.eval t=l (curve t)) ∧ q.coeff 1=l x := by
  classical
  let b := Module.finBasis ℂ V
  let c := Module.finBasis ℂ W
  let A' := A.toMatrix b c
  let B' := B.toMatrix b c
  have hMatrix (t : ℂ) : A'+t • B'=(A+t • B).toMatrix b c := by
    simp [A',B']
  have hRank (t : ℂ) : (A'+t • B').rank≤A'.rank := by
    rw [hMatrix, Matrix.rank_eq_finrank_range_toLin _ c b,
      Matrix.toLin_toMatrix]
    change finrank ℂ (LinearMap.range (A+t • B))≤(A.toMatrix b c).rank
    rw [Matrix.rank_eq_finrank_range_toLin _ c b,Matrix.toLin_toMatrix]
    exact hMax t
  have hf' : A' *ᵥ b.repr f =0 := by
    change A.toMatrix b c *ᵥ b.repr f=0
    rw [LinearMap.toMatrix_mulVec_repr,hf]
    simp
  have hx' : A' *ᵥ b.repr x+B' *ᵥ b.repr f=0 := by
    change A.toMatrix b c *ᵥ b.repr x+B.toMatrix b c *ᵥ b.repr f=0
    rw [LinearMap.toMatrix_mulVec_repr,LinearMap.toMatrix_mulVec_repr]
    funext i
    simpa only [map_add,Finsupp.add_apply,map_zero,Finsupp.zero_apply,Pi.add_apply,Pi.zero_apply] using
      congrArg (fun y : W => c.repr y i) hx
  obtain ⟨N,hN,h0,h1⟩ := paper_matrix_kernel_jet1405 A' B' hRank
    (b.repr f) (b.repr x) hf' hx'
  let curve (t : ℂ) := b.equivFun.symm (fun j => (N j).eval t)
  have hr (t : ℂ) : (b.repr (curve t) : Fin (finrank ℂ V) → ℂ)=
      fun j=>(N j).eval t := b.equivFun.apply_symm_apply _
  refine ⟨curve,?_,?_,?_⟩
  · intro t
    apply c.repr.injective
    apply DFunLike.ext
    intro i
    have h := hN t
    rw [hMatrix,←hr t,LinearMap.toMatrix_mulVec_repr] at h
    simpa only [map_zero,Finsupp.zero_apply,Pi.zero_apply] using congrFun h i
  · apply b.equivFun.injective
    exact (hr 0).trans (funext h0)
  · intro l
    refine ⟨∑ i,C (l (b i)) * N i,?_,?_⟩
    · intro t
      rw [Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_mul,Polynomial.eval_C]
      change _ = l (b.equivFun.symm _)
      rw [b.equivFun_symm_apply,map_sum]
      simp only [map_smul,smul_eq_mul]
      exact Finset.sum_congr rfl fun i _=>mul_comm _ _
    · rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul,h1]
      calc
        _ = ∑ i,l (b.repr x i • b i) := by
          simp only [map_smul,smul_eq_mul]
          exact Finset.sum_congr rfl fun i _=>mul_comm _ _
        _ = l (∑ i,b.repr x i • b i) := (map_sum l _ _).symm
        _ = l x := congrArg l (b.sum_repr x)

#print axioms paper_linear_kernel_jet1405
end RectangularH3.PaperPencil
