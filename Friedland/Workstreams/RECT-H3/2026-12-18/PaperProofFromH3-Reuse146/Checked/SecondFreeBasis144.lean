import SecondRecover144
namespace RectangularH3.Second
open Matrix
open scoped BigOperators
variable {I J F : Type*} [Fintype J] [DecidableEq I] [DecidableEq J] [Field F]
theorem lift_checked_minor_kernel144
    {Rows Cols : Type*} [Fintype Cols] {m n : ℕ}
    (A : Matrix Rows Cols F) (row : Fin m → Rows) (col : Fin n ≃ Cols)
    (P : Matrix (Fin m) (Fin n) F)
    (hP : P = A.submatrix row col)
    (hker : ∀ v : Fin n → F, P.mulVec v = 0 → v = 0) :
    ∀ v : Cols → F, A.mulVec v = 0 → v = 0 := by
  intro v hv
  have hp : P.mulVec (v ∘ col) = 0 := by
    rw [hP, Matrix.submatrix_mulVec_equiv]
    simp only [Function.comp_def, col.apply_symm_apply, hv]
    rfl
  have hz := hker _ hp
  funext j
  exact congrFun hz (col.symm j) |> fun h => by simpa [Function.comp_def] using h
def packedFreeBasis144 {d : ℕ} (N : Matrix I J F)
    (free : Fin d ↪ J) (row : J → I) : Matrix J (Fin d) F :=
  fun i k => if i ∈ Finset.univ.map free
    then if free k = i then 1 else 0 else -N (row i) (free k)
omit [Fintype J] [DecidableEq I] in
theorem packedFreeBasis144_recover {d : ℕ} (N : Matrix I J F)
    (free : Fin d ↪ J) (row : J → I) (v : J → F) :
    (packedFreeBasis144 N free row).mulVec (v ∘ free) =
      recoverPivot N (Finset.univ.map free) row v := by
  classical
  funext i
  by_cases hi : i ∈ Finset.univ.map free
  · obtain ⟨k,_,hk⟩ := Finset.mem_map.mp hi
    subst i
    simp [packedFreeBasis144, recoverPivot, Matrix.mulVec, dotProduct,
      free.injective.eq_iff, ite_mul]
  · simp [packedFreeBasis144, recoverPivot, hi, Matrix.mulVec, dotProduct,
      Finset.sum_map, Finset.sum_neg_distrib]
theorem packedFreeBasis144_spans {d : ℕ} (M N : Matrix I J F)
    (free : Fin d ↪ J) (row : J → I) (steps : List (I × J × F))
    (hN : N = replayReduced M steps)
    (hsteps : ∀ op ∈ steps, op.2.2 ≠ 0)
    (hrows : ∀ j k, j ∉ Finset.univ.map free → k ∉ Finset.univ.map free →
      N (row j) k = if k = j then 1 else 0) :
    ∀ v : J → F, M.mulVec v = 0 → ∃ u, (packedFreeBasis144 N free row).mulVec u = v := by
  intro v hv
  refine ⟨v ∘ free, ?_⟩
  rw [packedFreeBasis144_recover]
  subst N
  exact recoverPivot_eq_of_kernel M steps hsteps _ row hrows v v hv (fun _ _ => rfl)
#print axioms lift_checked_minor_kernel144
#print axioms packedFreeBasis144_spans
end RectangularH3.Second
namespace RectangularH3.Second
open Matrix
theorem lift_checked_minor_basis144
    {F Rows Cols : Type*} [Field F] [Fintype Cols] {m n d : ℕ}
    (A : Matrix Rows Cols F) (row : Fin m → Rows) (col : Fin n ≃ Cols)
    (P : Matrix (Fin m) (Fin n) F) (B : Matrix (Fin n) (Fin d) F)
    (hP : P = A.submatrix row col)
    (hker : ∀ v : Fin n → F, P.mulVec v = 0 → ∃ u, B.mulVec u = v) :
    ∀ v : Cols → F, A.mulVec v = 0 →
      ∃ u, (B.submatrix col.symm id).mulVec u = v := by
  intro v hv
  have hp : P.mulVec (v ∘ col) = 0 := by
    rw [hP, Matrix.submatrix_mulVec_equiv]
    simp only [Function.comp_def, col.apply_symm_apply, hv]
    rfl
  obtain ⟨u, hu⟩ := hker _ hp
  refine ⟨u, ?_⟩
  funext j
  change B.mulVec u (col.symm j) = v j
  simpa [Function.comp_def] using congrFun hu (col.symm j)
#print axioms lift_checked_minor_basis144
end RectangularH3.Second
