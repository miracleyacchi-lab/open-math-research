import ThirdG7PairedSlotData2018

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I S : Type*} [Field K] [Fintype I] [DecidableEq I]
  [Fintype S] [DecidableEq S] {m k : ℕ}

noncomputable def g7PairedSlotEval (d : MvPolynomial (Fin m) K)
    (z : Fin m → K) (s : Fin k → K) (hd : eval z d ≠ 0) :
    Localization.Away (g7PairedSlotPolynomial d k) →ₐ[K] K :=
  g7PathEval (g7PairedSlotPolynomial d k) (Fin.addCases z s)
    (by rwa [g7PairedSlotPolynomial, g7_append_old_parameters])

omit [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] in
theorem g7_paired_slot_eval_old
    (d : MvPolynomial (Fin m) K) (z : Fin m → K) (s : Fin k → K)
    (hd : eval z d ≠ 0) (v : Localization.Away d) :
    g7PairedSlotEval d z s hd (g7AppendPathMap d k v) = g7PathEval d z hd v :=
  g7_append_path_specialization d z s hd v

/-- The appended coordinates read the same diagonal test of the original
left representative; the new right slots cannot alter that test. -/
theorem g7_paired_slot_eval_diagonal
    (d : MvPolynomial (Fin m) K) (z : Fin m → K) (s : Fin k → K)
    (hd : eval z d ≠ 0)
    (A : Matrix S I (Localization.Away d)) (c : S ↪ I)
    (hpA : IsUnit (A.submatrix id c).det)
    (x : I → Localization.Away d) (j : { i // i ∉ Set.range c }) :
    g7PairedSlotEval d z s hd
      (g7SymbolicStackedTest (g7PairedSlotPolynomial d k) (A.map (g7AppendPathMap d k))
        c (g7AppendPathMap d k ∘ x) j) =
      g7PathEval d z hd (g7SymbolicStackedTest d A c x j) := by
  let a := g7SymbolicStackedTest d A c x j
  let g := g7AppendPathMap d k
  have h : g a =
      g7SymbolicStackedTest (g7PairedSlotPolynomial d k) (A.map g) c (g ∘ x) j :=
    g7_path_map_symbolic_test d _ g A c hpA x j
  exact (congrArg (g7PairedSlotEval d z s hd) h).symm.trans
    (g7_paired_slot_eval_old d z s hd a)

#print axioms g7_paired_slot_eval_old
#print axioms g7_paired_slot_eval_diagonal
end RectangularH3.ThirdG9
