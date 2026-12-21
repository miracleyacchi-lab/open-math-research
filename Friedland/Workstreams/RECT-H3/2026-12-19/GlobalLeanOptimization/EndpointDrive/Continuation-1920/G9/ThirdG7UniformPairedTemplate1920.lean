import ThirdG7FixedPairedPath1920

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I S P Q : Type*} [Field K] [Fintype I] [DecidableEq I]
  [Fintype S] [DecidableEq S] [Fintype P] [Fintype Q] {m : ℕ}

/-- One fixed paired-branch template with the actual right diagonal
pivot. The denominator and the whole symbolic right vector are chosen
before any physical specialization. This consumes the same fixed
stacked frame as the left chart and introduces no unused right slot. -/
theorem g7_fixed_paired_right_template
    (d : MvPolynomial (Fin m) K)
    (M : Matrix S I (Localization.Away d)) (c : S ↪ I)
    (hp : IsUnit (M.submatrix id c).det)
    (x : I → Localization.Away d) (j : {i // i ∉ Set.range c})
    (w : {l : {i // i ∉ Set.range c} // l ≠ j} → Localization.Away d) :
    ∃ (a : MvPolynomial (Fin m) K)
      (Y : I → Localization.Away (d*a)),
      ∀ (z : Fin m → K) (hd : eval z d ≠ 0)
        (_hTest : g7PathEval d z hd (g7SymbolicStackedTest d M c x j) ≠ 0)
        (U : Matrix Q I K) (p : P → I) (r : S → P ⊕ Q)
        (_hM : M.map (g7PathEval d z hd) = (g7StackRows U p).submatrix r id)
        (_hRank : (g7StackRows U p).rank = Fintype.card S)
        (_hDet : ((g7StackRows U p).submatrix r c).det ≠ 0)
        (y : (g7LiteralStacked U p).ker),
        dotProduct (fun i => g7PathEval d z hd (x i)) y.val = 0 →
        (∀ l, g7PathEval d z hd (w l) = y.val l.val.val) →
        ∃ ha : eval z (d*a) ≠ 0, (fun i => g7PathEval (d*a) z ha (Y i)) = y.val := by
  classical
  let T : Unit → Localization.Away d := fun _ => g7SymbolicStackedTest d M c x j
  obtain ⟨a,hD,hU⟩ := g7_fixed_path_open d T
  let g : Localization.Away d →+* Localization.Away (d*a) :=
      IsLocalization.Away.awayToAwayRight d a
  let N := M.map g
  let X := g ∘ x
  have hP : IsUnit (N.submatrix id c).det := by
    change IsUnit (g.mapMatrix (M.submatrix id c)).det
    rw [← g.map_det]
    exact hp.map g
  have hJ : IsUnit (g7SymbolicStackedTest (d*a) N c X j) := by
    rw [← g7_path_map_symbolic_test d (d*a) g M c hp x j]
    exact hU ()
  let Y := g7RationalRepresentativeFill (d*a) N c 0
    (g7RationalDiagonalFill (d*a) (g7SymbolicStackedTest (d*a) N c X) j hJ (g ∘ w))
  refine ⟨a,Y,?_⟩
  intro z hd hTest U p r hM hRank hDet y hxy hw
  have ha : eval z (d*a) ≠ 0 := hD z hd (fun _ => hTest)
  let f := g7PathEval (d*a) z ha
  have hEval (u : Localization.Away d) : f (g u) = g7PathEval d z hd u :=
    g7_path_eval_extend d a z hd ha u
  have hN : N.map f = (g7StackRows U p).submatrix r id := by
    rw [← hM]
    ext i j
    exact hEval (M i j)
  have hX : (fun i => f (X i)) = fun i => g7PathEval d z hd (x i) :=
    funext fun i => hEval (x i)
  have hW (l : {l : {i // i ∉ Set.range c} // l ≠ j}) :
      f ((g ∘ w) l) = y.val l.val.val := (hEval (w l)).trans (hw l)
  refine ⟨ha,?_⟩
  exact g7_symbolic_paired_right_readback (d*a) z ha N c hP U p r hN hRank hDet X y
    (hX.symm ▸ hxy) j hJ (g ∘ w) hW

#print axioms g7_fixed_paired_right_template
end RectangularH3.ThirdG9
