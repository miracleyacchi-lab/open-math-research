import PaperPolynomialKernelFrame1442
import SharedSpinePolynomialRankExtend

namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Polynomial
noncomputable section
variable {I E J L : Type} [Fintype I] [Fintype E] [Fintype J] [Fintype L]

/-- Actual S_i on the original physical T_i (columns in the primal
coordinates) after imposing the original moving P0 forms F. -/
def paperMovingS_i1442 (F : Matrix E J ℂ[X]) (T : Matrix E L ℂ) (t : ℂ) :
    Submodule ℂ (E→ℂ) :=
  (LinearMap.ker (((F.map (Polynomial.evalRingHom t))ᵀ*T).mulVecLin)).map T.mulVecLin

/-- Same actual S=Σ S_i. The max S dimension is required only on
the actual regular parameter set, as in the original rank-open
selection. All S_i and Z frame choices are then made from that one
curve through the original labels. -/
theorem paper_actual_enlarged_frame1442
    (F : Matrix E J ℂ[X]) (T : I→Matrix E L ℂ)
    (hArank : ∀ i t,
      (((F.map (Polynomial.evalRingHom t))ᵀ*T i)).rank≤
      (((F.map (Polynomial.evalRingHom 0))ᵀ*T i)).rank)
    (U : Set ℂ) (hU : U.Infinite)
    (hSmax : ∀ t∈U,
      finrank ℂ (⨆ i,paperMovingS_i1442 F (T i) t : Submodule ℂ (E→ℂ))≤
      finrank ℂ (⨆ i,paperMovingS_i1442 F (T i) 0 : Submodule ℂ (E→ℂ))) :
    ∃ (M N : ℕ) (S : Matrix E (Fin M) ℂ[X])
      (Z : Matrix E (Fin N) ℂ[X]) (guard : ℂ[X]),
      guard.eval 0≠0 ∧ ∀ t : ℂ, guard.eval t≠0 →
      LinearMap.range (S.map (Polynomial.evalRingHom t)).mulVecLin=
        (⨆ i,paperMovingS_i1442 F (T i) t) ∧
      LinearMap.range (Z.map (Polynomial.evalRingHom t)).mulVecLin=
        LinearMap.ker (S.map (Polynomial.evalRingHom t))ᵀ.mulVecLin ∧
      LinearMap.range (F.map (Polynomial.evalRingHom t)).mulVecLin≤
        LinearMap.range (Z.map (Polynomial.evalRingHom t)).mulVecLin ∧
      (Z.map (Polynomial.evalRingHom t)).rank=N := by
  classical
  let A i := Fᵀ*(T i).map (Polynomial.C : ℂ→+* ℂ[X])
  have hA (i : I) (t : ℂ) :
      (A i).map (Polynomial.evalRingHom t)=(F.map (Polynomial.evalRingHom t))ᵀ*T i := by
    unfold A
    rw [Matrix.map_mul]
    congr 1
    ext
    exact Polynomial.eval_C
  have hMax (i : I) (t : ℂ) : ((A i).map (Polynomial.evalRingHom t)).rank≤((A i).map (Polynomial.evalRingHom 0)).rank := by
    rw [hA,hA]
    exact hArank i t
  let n i := finrank ℂ (LinearMap.ker ((A i).map (Polynomial.evalRingHom 0)).mulVecLin)
  have hframe (i : I) : ∃ (N : Matrix L (Fin (n i)) ℂ[X]) (G : ℂ[X]),
      G.eval 0≠0 ∧
      (∀ t : ℂ, LinearMap.range (N.map (Polynomial.evalRingHom t)).mulVecLin ≤
        LinearMap.ker ((A i).map (Polynomial.evalRingHom t)).mulVecLin) ∧
      ∀ t : ℂ, G.eval t≠0 →
      LinearMap.range (N.map (Polynomial.evalRingHom t)).mulVecLin =
        LinearMap.ker ((A i).map (Polynomial.evalRingHom t)).mulVecLin ∧
      (N.map (Polynomial.evalRingHom t)).rank=n i :=
    paper_polynomial_kernel_frame1442 (A i) (hMax i)
  choose N G hG hIncl hN using hframe
  let G₀ := ∏ i,G i
  have hG₀ : G₀.eval 0≠0 := by
    change (Polynomial.evalRingHom 0) G₀≠0
    rw [show G₀=∏ i,G i from rfl,map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _=>hG i
  have hGAll (t : ℂ) (ht : G₀.eval t≠0) (i : I) : (G i).eval t≠0 := by
    intro h
    apply ht
    change (Polynomial.evalRingHom t) G₀=0
    rw [show G₀=∏ i,G i from rfl,map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h
  let B := (Σ i,Fin (n i))
  let S₁ : Matrix E B ℂ[X] := fun e ij=>((T ij.1).map (Polynomial.C : ℂ→+* ℂ[X])*N ij.1) e ij.2
  have hCol (t : ℂ) (i : I) (j : Fin (n i)) :
      (S₁.map (Polynomial.evalRingHom t)).col ⟨i,j⟩=
        (T i)*ᵥ ((N i).map (Polynomial.evalRingHom t)).col j := by
    funext e
    change (Polynomial.eval t) (((T i).map (Polynomial.C : ℂ→+* ℂ[X])*N i) e j)=_
    simp only [Matrix.mul_apply,Polynomial.eval_finsetSum,Polynomial.eval_mul,
      Matrix.map_apply,Polynomial.eval_C,Matrix.mulVec,dotProduct,Matrix.col_apply]
    rfl
  have hRangeS (t : ℂ) (ht : G₀.eval t≠0) :
      LinearMap.range (S₁.map (Polynomial.evalRingHom t)).mulVecLin=
        ⨆ i,paperMovingS_i1442 F (T i) t := by
    rw [Matrix.range_mulVecLin]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨⟨i,j⟩,rfl⟩
      rw [hCol]
      apply (le_iSup (fun i=>paperMovingS_i1442 F (T i) t) i)
      refine ⟨((N i).map (Polynomial.evalRingHom t)).col j,?_,rfl⟩
      change _∈LinearMap.ker (((F.map (Polynomial.evalRingHom t))ᵀ*T i).mulVecLin)
      rw [←hA,←(hN i t (hGAll t ht i)).1,Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨j,rfl⟩
    · apply iSup_le
      intro i
      unfold paperMovingS_i1442
      rw [←hA,←(hN i t (hGAll t ht i)).1,Matrix.range_mulVecLin,Submodule.map_span,Submodule.span_le]
      rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
      exact Submodule.subset_span ⟨⟨i,j⟩,hCol t i j⟩
  have hSrank (t : ℂ) :
      (S₁.map (Polynomial.evalRingHom t)).rank≤(S₁.map (Polynomial.evalRingHom 0)).rank := by
    have hn : G₀≠0 := by intro h; exact hG₀ (by rw [h,Polynomial.eval_zero])
    let V := U\{t | Polynomial.IsRoot G₀ t}
    have hV : V.Infinite := hU.sdiff (Polynomial.finite_setOfPred_isRoot hn)
    apply RectangularH3.SharedSpine.polynomial_matrix_rank_bound_of_infinite S₁
      (S₁.map (Polynomial.evalRingHom 0)).rank V hV _ t
    intro q hq
    have hh : G₀.eval q≠0 := hq.2
    change finrank ℂ (LinearMap.range (S₁.map (Polynomial.evalRingHom q)).mulVecLin)≤
      finrank ℂ (LinearMap.range (S₁.map (Polynomial.evalRingHom 0)).mulVecLin)
    rw [hRangeS q hh,hRangeS 0 hG₀]
    exact hSmax q hq.1
  let K := LinearMap.ker (S₁ᵀ.map (Polynomial.evalRingHom 0)).mulVecLin
  let m := finrank ℂ K
  have hZmax (t : ℂ) :
      (S₁ᵀ.map (Polynomial.evalRingHom t)).rank≤(S₁ᵀ.map (Polynomial.evalRingHom 0)).rank := by
    change ((S₁.map (Polynomial.evalRingHom t))ᵀ).rank≤((S₁.map (Polynomial.evalRingHom 0))ᵀ).rank
    rw [Matrix.rank_transpose,Matrix.rank_transpose]
    exact hSrank t
  obtain ⟨Z,Gz,hGz,hZincl,hZ⟩ := paper_polynomial_kernel_frame1442 S₁ᵀ hZmax
  let R : Matrix E (Fin (Fintype.card B)) ℂ[X] := S₁.submatrix _root_.id (Fintype.equivFin B).symm
  let guard := G₀*Gz
  have hg : guard.eval 0≠0 := by
    rw [show guard=G₀*Gz from rfl,Polynomial.eval_mul]
    exact mul_ne_zero hG₀ hGz
  refine ⟨Fintype.card B,m,R,Z,guard,hg,?_⟩
  intro t ht
  have h₀ : G₀.eval t≠0 := by intro h; exact ht (by simp [guard,Polynomial.eval_mul,h])
  have hz : Gz.eval t≠0 := by intro h; exact ht (by simp [guard,Polynomial.eval_mul,h])
  have hR :
      LinearMap.range (R.map (Polynomial.evalRingHom t)).mulVecLin=
        LinearMap.range (S₁.map (Polynomial.evalRingHom t)).mulVecLin := by
    rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin]
    congr 1
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨(Fintype.equivFin B).symm j,by ext i; rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨Fintype.equivFin B j,by ext i; simp [R]⟩
  have hKer :
      LinearMap.ker (S₁.map (Polynomial.evalRingHom t))ᵀ.mulVecLin=
        LinearMap.ker (R.map (Polynomial.evalRingHom t))ᵀ.mulVecLin := by
    ext x
    constructor <;> intro hx <;> apply LinearMap.mem_ker.mpr <;> funext j
    · simpa [R,Matrix.vecMul,Matrix.mulVec,dotProduct] using congrFun (LinearMap.mem_ker.mp hx) ((Fintype.equivFin B).symm j)
    · have he := congrFun (LinearMap.mem_ker.mp hx) (Fintype.equivFin B j)
      simpa [R,Matrix.vecMul,Matrix.mulVec,dotProduct] using he
  have hZr := (hZ t hz).1
  change LinearMap.range (Z.map (Polynomial.evalRingHom t)).mulVecLin=
    LinearMap.ker (S₁.map (Polynomial.evalRingHom t))ᵀ.mulVecLin at hZr
  refine ⟨hR.trans (hRangeS t h₀),hZr.trans hKer,?_,(hZ t hz).2⟩
  rw [hZr]
  have hZero : ((F.map (Polynomial.evalRingHom t))ᵀ*(S₁.map (Polynomial.evalRingHom t)))=0 := by
    ext i ⟨k,j⟩
    have hn : ((N k).map (Polynomial.evalRingHom t)).col j ∈
        LinearMap.ker ((A k).map (Polynomial.evalRingHom t)).mulVecLin := by
      apply hIncl k t
      rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨j,rfl⟩
    have hh := LinearMap.mem_ker.mp hn
    rw [hA] at hh
    change ((F.map (Polynomial.evalRingHom t))ᵀ*ᵥ (S₁.map (Polynomial.evalRingHom t)).col ⟨k,j⟩) i=0
    rw [hCol,mulVec_mulVec]
    exact congrFun hh i
  have hZero' : (S₁.map (Polynomial.evalRingHom t))ᵀ*(F.map (Polynomial.evalRingHom t))=0 := by
    have hh := congrArg Matrix.transpose hZero
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero] using hh
  rintro _ ⟨x,rfl⟩
  apply LinearMap.mem_ker.mpr
  change _*ᵥ (_*ᵥx)=0
  rw [mulVec_mulVec,hZero',zero_mulVec]

#print axioms paper_actual_enlarged_frame1442
end
end RectangularH3.PaperPencil
