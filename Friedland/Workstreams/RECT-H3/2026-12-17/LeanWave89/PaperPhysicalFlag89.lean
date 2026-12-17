import PaperRankMinor85

/-! Normalize a genuine plane on a physical pivot; then the omitted rows
are the only free coefficients, including for subplanes in its coordinates. -/
namespace RectangularH3.Paper
open Matrix Module
open scoped Matrix
variable {K I J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem choose_physical_rows89 [Fintype I] (A : Matrix I J K)
    (h : LinearIndependent K A.col) :
    ∃ e : J ↪ I, (A.submatrix e id).det ≠ 0 := by
  classical
  have hr : A.rank = Fintype.card J := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card h]
  have hs : Function.Surjective Aᵀ.mulVec := by
    change Function.Surjective Aᵀ.mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    change Aᵀ.rank = _
    rw [Matrix.rank_transpose, hr, Module.finrank_fintype_fun_eq_card]
  obtain ⟨e,he⟩ := select_pivot81 Aᵀ hs
  have hT : Aᵀ.submatrix id e = (A.submatrix e id)ᵀ := rfl
  rw [hT, Matrix.det_transpose] at he
  exact ⟨e,he⟩

theorem normalized_physical_basis89 (A : Matrix I J K) (e : J ↪ I)
    (h : (A.submatrix e id).det ≠ 0) :
    ∃ N : Matrix I J K, N.submatrix e id=1 ∧
      Set.range N.mulVec = Set.range A.mulVec := by
  classical
  let B := A.submatrix e id
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr h
  let N := A*B⁻¹
  have hmul : B*B⁻¹=(1 : Matrix J J K) := Matrix.mul_nonsing_inv B hu
  have hinv : B⁻¹*B=(1 : Matrix J J K) := Matrix.nonsing_inv_mul B hu
  refine ⟨N,?_,?_⟩
  · have he : N.submatrix e id=B*B⁻¹ := by
      ext i j
      rfl
    exact he.trans hmul
  · ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨B⁻¹ *ᵥ y,Matrix.mulVec_mulVec y A B⁻¹⟩
    · rintro ⟨y,rfl⟩
      refine ⟨B *ᵥ y,?_⟩
      change (A*B⁻¹) *ᵥ (B *ᵥ y)=A *ᵥ y
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,hinv,Matrix.mul_one]

noncomputable def pivotGraph89 (e : J ↪ I)
    (T : Matrix {i : I // i ∉ Set.range e} J K) : Matrix I J K := by
  classical
  exact fun i j => if hi : i ∈ Set.range e then (1 : Matrix J J K) (Classical.choose hi) j
    else T ⟨i,hi⟩ j

theorem pivot_graph_recovers89 (e : J ↪ I) (N : Matrix I J K)
    (hN : N.submatrix e id = 1) :
    pivotGraph89 e (fun i j => N i.val j) = N := by
  classical
  ext i j
  change (if h : i ∈ Set.range e then (1 : Matrix J J K) (Classical.choose h) j else N i j) = N i j
  by_cases hi : i ∈ Set.range e
  · rw [dif_pos hi]
    have he := congrArg (fun M : Matrix J J K => M (Classical.choose hi) j) hN
    change N (e (Classical.choose hi)) j = (1 : Matrix J J K) (Classical.choose hi) j at he
    rw [Classical.choose_spec hi] at he
    exact he.symm
  · exact dif_neg hi

#print axioms choose_physical_rows89
#print axioms normalized_physical_basis89
#print axioms pivot_graph_recovers89
end RectangularH3.Paper
