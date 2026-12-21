import ThirdG7RationalCentreTransport1759
import ThirdG9PivotRationalImage1312

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I J P : Type*} [Field K] [Fintype I] [Fintype J] [Fintype P]
  [DecidableEq P] {m : ℕ}

/-- Fixed-polynomial templates in the nondoubled original rank slots.
They are chosen from the discrete chart code before choosing a point M. -/
noncomputable def g7RankPolyRows (r : P → I) (c : P → J) (u v : P)
    (e : PivotSlots r u (c v) ≃ Fin m) : Matrix P J (MvPolynomial (Fin m) K) := by
  classical
  exact fun a j => if h : (a,j) = (u,c v) then 1 else X (e (.inl ⟨(a,j),h⟩))

noncomputable def g7RankPolyCols (r : P → I) (c : P → J) (u v : P)
    (e : PivotSlots r u (c v) ≃ Fin m) : Matrix I P (MvPolynomial (Fin m) K) := by
  classical
  exact fun i b => if h : i ∈ Set.range r
    then g7RankPolyRows r c u v e (Classical.choose h) (c b)
    else X (e (.inr (⟨i,h⟩,b)))

omit [Fintype I] [Fintype J] [Fintype P] in
theorem g7_rank_rows_poly_eval (r : P → I) (c : P → J) (u v : P)
    (e : PivotSlots r u (c v) ≃ Fin m) (t : Fin m → K) :
    (g7RankPolyRows r c u v e).map (eval t) = pivotRows r c u v (t ∘ e) := by
  classical
  ext a j
  change eval t (g7RankPolyRows r c u v e a j) = pivotRows r c u v (t ∘ e) a j
  by_cases h : (a,j) = (u,c v)
  · simp [g7RankPolyRows,pivotRows,h]
  · simp [g7RankPolyRows,pivotRows,h]

omit [Fintype I] [Fintype J] in
theorem g7_rank_cols_poly_eval (r : P → I) (c : P → J) (u v : P)
    (e : PivotSlots r u (c v) ≃ Fin m) (t : Fin m → K) :
    (g7RankPolyCols r c u v e).map (eval t) = pivotCols r c u v (t ∘ e) := by
  classical
  ext i b
  change eval t (g7RankPolyCols r c u v e i b) = pivotCols r c u v (t ∘ e) i b
  by_cases h : i ∈ Set.range r
  · simp only [g7RankPolyCols,pivotCols,dif_pos h]
    exact congrFun (congrFun (g7_rank_rows_poly_eval r c u v e t) (Classical.choose h)) (c b)
  · simp [g7RankPolyCols,pivotCols,h]

/-- The actual projective rank-matrix starting chart now has a fixed
rational coefficient matrix and a single polynomial denominator,
rather than merely a pointwise numerical rational-image assertion. -/
theorem g7_fixed_normalized_rank_chart
    (r : P → I) (c : P → J) (u v : P) (e : PivotSlots r u (c v) ≃ Fin m) :
    ∃ (d : MvPolynomial (Fin m) K) (N : Matrix I J (Localization.Away d)),
    ∀ M : Matrix I J K, M (r u) (c v) = 1 →
      M.rank = Fintype.card P → (M.submatrix r c).det ≠ 0 →
      ∃ (t : Fin m → K) (ht : eval t d ≠ 0),
        N.map (g7PathEval d t ht) = M := by
  classical
  let A := g7RankPolyRows (K := K) r c u v e
  let C := g7RankPolyCols (K := K) r c u v e
  let d := (A.submatrix id c).det
  let g := algebraMap (MvPolynomial (Fin m) K) (Localization.Away d)
  let A' := A.map g
  let C' := C.map g
  let B := A'.submatrix id c
  have hB : IsUnit B.det := by
    change IsUnit (g.mapMatrix (A.submatrix id c)).det
    rw [← g.map_det]
    exact IsLocalization.Away.algebraMap_isUnit d
  refine ⟨d,C' * (B⁻¹ * A'),?_⟩
  intro M hn hr hp
  let t := readPivotSlots M r c u v ∘ e.symm
  have hSlots : t ∘ e = readPivotSlots M r c u v := by funext j; simp [t]
  have hAr : A.map (eval t) = M.submatrix r id := by
    rw [g7_rank_rows_poly_eval,hSlots]
    ext a j
    unfold pivotRows
    split
    · rename_i h
      have ha : a = u := congrArg Prod.fst h
      have hj : j = c v := congrArg Prod.snd h
      subst a; subst j
      exact hn.symm
    · rfl
  have ht : eval t d ≠ 0 := by
    change eval t (A.submatrix id c).det ≠ 0
    rw [(eval t).map_det]
    change ((A.map (eval t)).submatrix id c).det ≠ 0
    rwa [hAr]
  refine ⟨t,ht,?_⟩
  let f := g7PathEval d t ht
  let F := f.toRingHom
  have hAmap : A'.map F = pivotRows r c u v (t ∘ e) := by
    rw [← g7_rank_rows_poly_eval]
    ext i j
    exact g7_path_eval_polynomial d (A i j) t ht
  have hCmap : C'.map F = pivotCols r c u v (t ∘ e) := by
    rw [← g7_rank_cols_poly_eval]
    ext i j
    exact g7_path_eval_polynomial d (C i j) t ht
  have hInv : (B⁻¹ * A').map F = ((A'.map F).submatrix id c)⁻¹ * A'.map F := by
    ext i j
    have hp' : IsUnit (B.submatrix id id).det := hB
    have he := congrFun (g7_rational_prefix_lift_readback d t ht B id hp' (A'.col j)) i
    change F ((B⁻¹ *ᵥ A'.col j) i) =
      (((B.map F)⁻¹) *ᵥ (F ∘ A'.col j)) i at he
    exact he
  change (C' * (B⁻¹ * A')).map F = M
  rw [Matrix.map_mul,hInv,hAmap,hCmap,hSlots]
  exact normalized_mem_pivot_rational_image M r c u v hn hr hp

#print axioms g7_fixed_normalized_rank_chart
end RectangularH3.ThirdG9
