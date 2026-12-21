import ThirdG7UniformPairedTemplate1920
import ThirdG7ActualDiagonalChoice1920

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I S P Q : Type*} [Field K] [Fintype I] [DecidableEq I]
  [Fintype S] [DecidableEq S] [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
  {m k : ℕ}

/-- Genuine finite extension family for the paired-nonradical branch.
Only the right off-pivot labels are new slots. The same already
constructed left factor and the original centre pivots are retained.
The entire family, including all denominators, precedes specialization. -/
theorem g7_finite_paired_extensions
    (d : MvPolynomial (Fin m) K)
    (A : Matrix S I (Localization.Away d)) (c : S ↪ I)
    (hpA : IsUnit (A.submatrix id c).det) (x : I → Localization.Away d)
    (e : ∀ j : {i // i ∉ Set.range c},
      {l : {i // i ∉ Set.range c} // l ≠ j} ≃ Fin k) :
    ∃ (D : {i // i ∉ Set.range c} → MvPolynomial (Fin (m+k)) K)
      (G : ∀ j, Localization.Away d →+* Localization.Away (D j))
      (X Y : ∀ j, I → Localization.Away (D j)),
      ∀ (z : Fin m → K) (hd : eval z d ≠ 0)
        (U : Matrix I P K) (V : Matrix Q I K) (p : P → I) (q : Q → I) (r : S → Q ⊕ P)
        (_hp : (U.submatrix p id).det ≠ 0) (_hq : (Vᵀ.submatrix q id).det ≠ 0) (_hVU : V * U = 0)
        (_hA : A.map (g7PathEval d z hd) = (g7StackRows Uᵀ q).submatrix r id)
        (_hRank : (g7StackRows Uᵀ q).rank = Fintype.card S)
        (_hDet : ((g7StackRows Uᵀ q).submatrix r c).det ≠ 0)
        (_hx : V *ᵥ (fun i => g7PathEval d z hd (x i)) = 0)
        (_hxp : (fun i => g7PathEval d z hd (x i)) ∘ p = 0)
        (_hn : (fun i => g7PathEval d z hd (x i)) ≠ 0)
        (y : (g7LiteralStacked Uᵀ q).ker),
        dotProduct (fun i => g7PathEval d z hd (x i)) y.val = 0 →
        ∃ (j : {i // i ∉ Set.range c}) (s : Fin k → K)
          (h : eval (Fin.addCases z s) (D j) ≠ 0),
          (fun i => g7PathEval (D j) (Fin.addCases z s) h (X j i)) =
            (fun i => g7PathEval d z hd (x i)) ∧
          (fun i => g7PathEval (D j) (Fin.addCases z s) h (Y j i)) = y.val ∧
          ∀ v : Localization.Away d,
            g7PathEval (D j) (Fin.addCases z s) h (G j v) = g7PathEval d z hd v := by
  classical
  let d' := rename (Fin.castAdd k) d
  let g := g7AppendPathMap d k
  let A' := A.map g
  let x' := g ∘ x
  have hA' : IsUnit (A'.submatrix id c).det := by
    change IsUnit (g.mapMatrix (A.submatrix id c)).det
    rw [← g.map_det]
    exact hpA.map g
  let w (j : {i // i ∉ Set.range c}) (l : {l : {i // i ∉ Set.range c} // l ≠ j}) :
      Localization.Away d' :=
    algebraMap (MvPolynomial (Fin (m+k)) K) (Localization.Away d')
      (X (Fin.natAdd m (e j l)))
  have choiceFor (j : {i // i ∉ Set.range c}) :=
    g7_fixed_paired_right_template (P := Q) (Q := P) d' A' c hA' x' j (w j)
  let a := fun j => Classical.choose (choiceFor j)
  let Y := fun j => Classical.choose (Classical.choose_spec (choiceFor j))
  have hY (j : {i // i ∉ Set.range c}) :=
    Classical.choose_spec (Classical.choose_spec (choiceFor j))
  let G (j : {i // i ∉ Set.range c}) : Localization.Away d →+* Localization.Away (d' * a j) :=
    (IsLocalization.Away.awayToAwayRight d' (a j)).comp g
  let X' (j : {i // i ∉ Set.range c}) (i : I) : Localization.Away (d' * a j) :=
    G j (x i)
  refine ⟨fun j => d' * a j,G,X',Y,?_⟩
  intro z hd U V p q r hp hq hVU hA hRank hDet hx hxp hn y hxy
  obtain ⟨j,hTest⟩ := g7_choose_actual_symbolic_diagonal d z hd A c hpA U V p q r hp hq
    hVU hA hRank hDet x hx hxp hn
  let s : Fin k → K := fun i => y.val ((e j).symm i).val.val
  let z' : Fin (m+k) → K := fun i => Fin.addCases z s i
  have hd' : eval z' d' ≠ 0 := by rwa [g7_append_old_parameters]
  have hEval (t : Localization.Away d) :
      g7PathEval d' z' hd' (g t) = g7PathEval d z hd t :=
    g7_append_path_specialization d z s hd t
  have hAmap : A'.map (g7PathEval d' z' hd') = (g7StackRows Uᵀ q).submatrix r id := by
    rw [← hA]
    ext i j
    exact hEval (A i j)
  have hxmap : (fun i => g7PathEval d' z' hd' (x' i)) = fun i => g7PathEval d z hd (x i) :=
    funext fun i => hEval (x i)
  have hPaired : g7PathEval d' z' hd' (g7SymbolicStackedTest d' A' c x' j) ≠ 0 := by
    change g7PathEval d' z' hd' (g7SymbolicStackedTest d' (A.map g) c (g ∘ x) j) ≠ 0
    rw [← g7_path_map_symbolic_test d d' g A c hpA x j,hEval]
    exact hTest
  have hW (l : {l : {i // i ∉ Set.range c} // l ≠ j}) :
      g7PathEval d' z' hd' (w j l) = y.val l.val.val := by
    change g7PathEval d' z' hd'
      (algebraMap (MvPolynomial (Fin (m+k)) K) (Localization.Away d')
        (X (Fin.natAdd m (e j l)))) = _
    rw [g7_append_new_slot_value d z s hd]
    simp [s]
  obtain ⟨h,hy⟩ := hY j z' hd' hPaired Uᵀ q r hAmap hRank hDet y (hxmap.symm ▸ hxy) hW
  have hG (v : Localization.Away d) :
      g7PathEval (d' * a j) z' h (G j v) = g7PathEval d z hd v :=
    (g7_path_eval_extend d' (a j) z' hd' h (g v)).trans (hEval v)
  exact ⟨j,s,h,funext fun i => hG (x i),hy,hG⟩

#print axioms g7_finite_paired_extensions
end RectangularH3.ThirdG9
