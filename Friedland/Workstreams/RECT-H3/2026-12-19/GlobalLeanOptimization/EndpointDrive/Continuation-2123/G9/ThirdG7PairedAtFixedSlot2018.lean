import ThirdG7PairedSlotData2018

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I S P Q : Type*} [Field K] [Fintype I] [DecidableEq I]
  [Fintype S] [DecidableEq S] [Fintype P] [Fintype Q] {m k : ℕ}

set_option maxHeartbeats 20000

/-- At a specified original right pivot j, the appended branch is fixed
before specialization; the original left parameters are preserved. -/
theorem g7_paired_at_fixed_slot
    (d : MvPolynomial (Fin m) K)
    (A : Matrix S I (Localization.Away d)) (c : S ↪ I)
    (hpA : IsUnit (A.submatrix id c).det) (x : I → Localization.Away d)
    (j : { i // i ∉ Set.range c }) (e : G7PairedOff j ≃ Fin k) :
    ∃ F : G7PairedSlotData d I k,
      ∀ (z : Fin m → K) (hd : eval z d ≠ 0)
        (_hj : g7PathEval d z hd (g7SymbolicStackedTest d A c x j) ≠ 0)
        (U : Matrix Q I K) (p : P → I) (r : S → P ⊕ Q)
        (_hA : A.map (g7PathEval d z hd) = (g7StackRows U p).submatrix r id)
        (_hRank : (g7StackRows U p).rank = Fintype.card S)
        (_hDet : ((g7StackRows U p).submatrix r c).det ≠ 0)
        (y : (g7LiteralStacked U p).ker),
        dotProduct (fun i => g7PathEval d z hd (x i)) y.val = 0 →
        let t : Fin (m+k) → K := Fin.addCases z (fun i => y.val (e.symm i).val.val)
        ∃ h : eval t F.D ≠ 0,
          let f : Localization.Away F.D →ₐ[K] K := @g7PathEval K _ (m+k) F.D t h
          f ∘ F.y = y.val ∧
          ∀ v : Localization.Away d, f (F.G v) = g7PathEval d z hd v := by
  classical
  let d' := g7PairedSlotPolynomial d k
  let g := g7AppendPathMap d k
  let A' := A.map g
  let x' := g ∘ x
  have hp' : IsUnit (A'.submatrix id c).det := g7_paired_slot_det d A c hpA
  obtain ⟨a,Y,hY⟩ := g7_fixed_paired_right_template (P := P) (Q := Q) d' A' c hp' x' j
    (g7PairedSlotVar d e)
  let G : Localization.Away d →+* Localization.Away (d' * a) :=
    (IsLocalization.Away.awayToAwayRight d' a).comp g
  refine ⟨⟨d'*a,G,Y⟩,?_⟩
  intro z hd hj U p r hA hRank hDet y hxy
  let s : Fin k → K := fun i => y.val (e.symm i).val.val
  let z' : Fin (m+k) → K := Fin.addCases z s
  have hd' : eval z' d' ≠ 0 := by
    change eval (Fin.addCases z s) (rename (Fin.castAdd k) d) ≠ 0
    rwa [g7_append_old_parameters]
  have hEval (v : Localization.Away d) :
      g7PathEval d' z' hd' (g v) = g7PathEval d z hd v :=
    g7_append_path_specialization d z s hd v
  have hAmap : A'.map (g7PathEval d' z' hd') = (g7StackRows U p).submatrix r id := by
    rw [← hA]
    ext i l
    exact hEval (A i l)
  have hxmap : (fun i => g7PathEval d' z' hd' (x' i)) = fun i => g7PathEval d z hd (x i) :=
    funext fun i => hEval (x i)
  have hTest : g7PathEval d' z' hd' (g7SymbolicStackedTest d' A' c x' j) ≠ 0 := by
    change g7PathEval d' z' hd' (g7SymbolicStackedTest d' (A.map g) c (g ∘ x) j) ≠ 0
    rw [← g7_path_map_symbolic_test d d' g A c hpA x j, hEval]
    exact hj
  have hw (l : G7PairedOff j) :
      g7PathEval d' z' hd' (g7PairedSlotVar d e l) = y.val l.val.val :=
    g7_paired_slot_data_readback d e z hd y.val l
  obtain ⟨h,hy⟩ := hY z' hd' hTest U p r hAmap hRank hDet y (hxmap.symm ▸ hxy) hw
  exact ⟨h,hy, fun v => (g7_path_eval_extend d' a z' hd' h (g v)).trans (hEval v)⟩

#print axioms g7_paired_at_fixed_slot
end RectangularH3.ThirdG9
