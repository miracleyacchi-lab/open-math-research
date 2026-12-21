import ThirdG7FourStrata2258
import ThirdG7LiteralStackReadback2123
import ThirdG7OriginalSelectedAxes2123

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I J : Type*} [Field K] [Fintype I] [DecidableEq I] {m p q n : ℕ}

/-- Exact physical step at one code: a fixed finite four-way family,
the original two stacked row matrices, and a shared specialization;
no determinant or independent synthesized right matrix is assumed. -/
theorem g7_fixed_original_code_residual_stratum2258
    (d : MvPolynomial (Fin m) K)
    (L : Matrix I J (Localization.Away d)) (R : Matrix J I (Localization.Away d))
    (C : G7LiteralFixedPivot I J p q) :
    let k := Fintype.card I-p-q
    let Codes := G7ResidualCodes {i // i ∉ Set.range C.cc}
    let n : Codes → ℕ := g7ResidualDomain m k k (k-1)
    ∃ F : ∀ b, G7ResidualPathData d I (n b),
      ∀ (z : Fin m → K) (hd : eval z d ≠ 0),
        let f := g7PathEval d z hd
        let U := (L.map f).submatrix id C.c.v
        let V := (R.map f).submatrix C.c.s id
        (∀ i, f (g7PrefixPivotDetTape d L R C.c i) ≠ 0) →
        f (g7RightStackedTape d L C.c C.rr C.cc) ≠ 0 →
        ∀ (x : (g7LiteralStacked V C.c.u).ker)
          (y : (g7LiteralStacked Uᵀ C.c.t).ker),
          V*U=0 → dotProduct x.val y.val=0 →
          ∃ b : Codes, G7ResidualMatches b x.val y.val ∧ G7CodeResidualRead d (F b) z hd x.val y.val := by
  classical
  dsimp only
  let k := Fintype.card I-p-q
  have hLcard : Fintype.card {i // i ∉ Set.range C.c.cc} = k := by
    rw [original_centre_free_slots,Fintype.card_fin]
    dsimp [k]
    omega
  have hRcard : Fintype.card {i // i ∉ Set.range C.cc} = k := by
    rw [original_centre_free_slots,Fintype.card_fin]
    dsimp [k]
    omega
  let eL := Fintype.equivFinOfCardEq hLcard
  let eR := Fintype.equivFinOfCardEq hRcard
  let eP (j : {i // i ∉ Set.range C.cc}) :=
    Fintype.equivFinOfCardEq ((g7_offPivot_card j).trans (congrArg (· - 1) hRcard))
  obtain ⟨a,hDom,hU,hV⟩ := g7_fixed_literal_pivot_open d L R C
  let g : Localization.Away d →+* Localization.Away (d*a) :=
    IsLocalization.Away.awayToAwayRight d a
  let A := (g7LeftPrefixStack d R C).map g
  let B := (g7RightPrefixStack d L C).map g
  obtain ⟨hA,hB⟩ := g7_literal_frame_units d a L R C hU hV
  obtain ⟨F,hF⟩ := g7_four_residual_extensions_stratum2258
    (P := Fin p) (Q := Fin q) (d*a) A C.c.cc B C.cc hA hB eL eR eP
  let H (b : G7ResidualCodes {i // i ∉ Set.range C.cc}) :
      G7ResidualPathData d I (g7ResidualDomain m k k (k-1) b) :=
    ⟨(F b).D, (F b).G.comp g, (F b).x, (F b).y⟩
  refine ⟨H,?_⟩
  intro z hd hOld hRight x y hVU hxy
  let f := g7PathEval d z hd
  let U := (L.map f).submatrix id C.c.v
  let V := (R.map f).submatrix C.c.s id
  have ha : eval z (d*a) ≠ 0 := hDom z hd hOld hRight
  let f' := g7PathEval (d*a) z ha
  have hg (v : Localization.Away d) : f' (g v) = f v :=
    g7_path_eval_extend d a z hd ha v
  have hLM : A.map f' = (g7StackRows V C.c.u).submatrix C.c.rr id := by
    rw [← g7_left_prefix_stack_readback d R C z hd]
    ext i j
    exact hg (g7LeftPrefixStack d R C i j)
  have hRM : B.map f' = (g7StackRows Uᵀ C.c.t).submatrix C.rr id := by
    rw [← g7_right_prefix_stack_readback d L C z hd]
    ext i j
    exact hg (g7RightPrefixStack d L C i j)
  have hp : (U.submatrix C.c.u id).det ≠ 0 := by
    have h := hOld (0 : Fin 3)
    rw [g7_prefix_pivot_tape_eval] at h
    exact h
  have hq : (Vᵀ.submatrix C.c.t id).det ≠ 0 := by
    have h := hOld (1 : Fin 3)
    rw [g7_prefix_pivot_tape_eval] at h
    change (((R.map f).submatrix C.c.s C.c.t)ᵀ).det ≠ 0
    rw [Matrix.det_transpose]
    exact h
  obtain ⟨hRank,hDet⟩ := g7_right_prefix_rank_from_tape d L C z hd hRight
  obtain ⟨b,hTag,t,ht,hx,hy,hCarry⟩ :=
    hF z ha U V C.c.u C.c.t C.c.rr C.rr hp hq hVU hLM hRM hRank hDet x y hxy
  exact ⟨b,hTag,t,ht,hx,hy,fun v => (hCarry (g v)).trans (hg v)⟩

#print axioms g7_fixed_original_code_residual_stratum2258
end RectangularH3.ThirdG9
