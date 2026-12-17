import ProjectiveNormalizedFrame142
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! A genuine quotient matrix with kernel equal to the span of the
actual radial columns admits a square completion whose selected rows
read that exact quotient. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section
variable {K U I W : Type*} [Field K] [Fintype U] [Fintype I] [Fintype W]
  [DecidableEq U] [DecidableEq W]

def completedQuotientMatrix142 (e : I ⊕ W ≃ U)
    (B : Matrix U I K) (C : Matrix U W K) : Matrix U U K :=
  (Matrix.fromCols B C).submatrix _root_.id e.symm

def quotientRows142 (e : I ⊕ W ≃ U) : Matrix W U K :=
  Matrix.of fun i p => if p=e (.inr i) then 1 else 0

omit [Fintype I] [Fintype W] [DecidableEq W] in
theorem quotient_rows_fromColumns142 (e : I ⊕ W ≃ U) (W' : Type*)
    (M : Matrix U W' K) :
    ∀ w j, (quotientRows142 (K:=K) e * M) w j = M (e (.inr w)) j := by
  classical
  intro w j
  simp [quotientRows142,Matrix.mul_apply,ite_mul]

private theorem determinant_of_surjective_mulVec142 (M : Matrix U U K)
    (h : Function.Surjective M.mulVec) : M.det≠0 := by
  classical
  obtain ⟨S,hS⟩ := M.mulVecLin.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  let T := LinearMap.toMatrix' S
  have hm : M*T=1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one]
    change M.mulVecLin.comp (Matrix.toLin' (LinearMap.toMatrix' S))=LinearMap.id
    rw [Matrix.toLin'_toMatrix',hS]
  intro hZero
  have h := congrArg Matrix.det hm
  simp [Matrix.det_mul,hZero] at h

theorem exists_quotient_matrix_completion142 (e : I ⊕ W ≃ U)
    (B : Matrix U I K) (S : Matrix W U K)
    (hS : Function.Surjective S.mulVec)
    (hKer : LinearMap.ker S.mulVecLin = LinearMap.range B.mulVecLin) :
    ∃ C : Matrix U W K,
      (completedQuotientMatrix142 e B C).det≠0 ∧
      S * completedQuotientMatrix142 e B C = quotientRows142 e := by
  classical
  obtain ⟨T,hT⟩ := S.mulVecLin.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hS)
  let C := LinearMap.toMatrix' T
  have hC : S*C=1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one]
    change S.mulVecLin.comp (Matrix.toLin' (LinearMap.toMatrix' T))=LinearMap.id
    rw [Matrix.toLin'_toMatrix',hT]
  have hB : S*B=0 := by
    ext p i
    have hk : B.col i ∈ LinearMap.ker S.mulVecLin := by
      rw [hKer]
      refine ⟨Pi.single i 1,?_⟩
      exact Matrix.mulVec_single_one B i
    have h := LinearMap.mem_ker.mp hk
    exact congrFun h p
  let M := completedQuotientMatrix142 e B C
  have hComp : S*M=quotientRows142 e := by
    have hCols : S*(Matrix.fromCols B C) = Matrix.fromCols 0 1 := by
      rw [Matrix.mul_fromCols,hB,hC]
    have hRes : S*M = (S*(Matrix.fromCols B C)).submatrix _root_.id e.symm := by
      unfold M completedQuotientMatrix142
      simpa only [Matrix.submatrix_id_id] using
        (Matrix.submatrix_mul S (Matrix.fromCols B C) _root_.id _root_.id e.symm Function.bijective_id).symm
    rw [hRes,hCols]
    ext p j
    cases hj : e.symm j with
    | inl i =>
      have hj' : j≠e (.inr p) := by
        intro h
        rw [h,e.symm_apply_apply] at hj
        cases hj
      simp [quotientRows142,Matrix.submatrix_apply,Matrix.fromCols,hj,hj']
    | inr w =>
      have hj' : j=e (.inr w) := (e.symm_apply_eq).mp hj
      rw [hj']
      simp [quotientRows142,Matrix.submatrix_apply,Matrix.fromCols,Matrix.one_apply,eq_comm]
  refine ⟨C,determinant_of_surjective_mulVec142 M ?_,hComp⟩
  intro u
  let w := S *ᵥ u
  have hu : u-C *ᵥ w ∈ LinearMap.ker S.mulVecLin := by
    apply LinearMap.mem_ker.mpr
    change S *ᵥ (u-C*ᵥ w)=0
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,hC,Matrix.one_mulVec]
    exact sub_self w
  rw [hKer] at hu
  obtain ⟨v,hv⟩ := hu
  let x : U → K := (Sum.elim v w) ∘ e.symm
  refine ⟨x,?_⟩
  have hx : x ∘ e = Sum.elim v w := by funext j; simp [x,Function.comp_def]
  change ((Matrix.fromCols B C).submatrix _root_.id e.symm)*ᵥ x=u
  rw [Matrix.submatrix_mulVec_equiv,Equiv.symm_symm,hx,Matrix.fromCols_mulVec_sumElim]
  change B*ᵥ v+C*ᵥ w=u
  rw [show B*ᵥ v=u-C*ᵥ w from hv,sub_add_cancel]

#print axioms exists_quotient_matrix_completion142
end
end RectangularH3.Projective
