import ThirdG7UniformPairedTemplate1920
import ThirdG7ActualDiagonalChoice1920

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I S : Type*} [Field K] [Fintype I] [DecidableEq I]
  [Fintype S] [DecidableEq S] {m k : ℕ}

abbrev G7PairedOff {I S : Type*} {c : S ↪ I} (j : {i // i ∉ Set.range c}) :=
  { l : {i // i ∉ Set.range c} // l ≠ j }

structure G7PairedSlotData (d : MvPolynomial (Fin m) K) (I : Type*) (k : ℕ) where
  D : MvPolynomial (Fin (m + k)) K
  G : Localization.Away d →+* Localization.Away D
  y : I → Localization.Away D

noncomputable abbrev g7PairedSlotPolynomial (d : MvPolynomial (Fin m) K) (k : ℕ) :=
  rename (Fin.castAdd k) d

noncomputable def g7PairedSlotVar (d : MvPolynomial (Fin m) K) {c : S ↪ I}
    {j : {i // i ∉ Set.range c}} (e : G7PairedOff j ≃ Fin k) (l : G7PairedOff j) :
    Localization.Away (g7PairedSlotPolynomial d k) :=
  algebraMap (MvPolynomial (Fin (m+k)) K) (Localization.Away (g7PairedSlotPolynomial d k))
    (X (Fin.natAdd m (e l)))

omit [Fintype I] [DecidableEq I] in
theorem g7_paired_slot_det
    (d : MvPolynomial (Fin m) K) (A : Matrix S I (Localization.Away d)) (c : S ↪ I)
    (hp : IsUnit (A.submatrix id c).det) :
    IsUnit (((A.map (g7AppendPathMap d k)).submatrix id c).det) := by
  change IsUnit ((g7AppendPathMap d k).mapMatrix (A.submatrix id c)).det
  rw [← (g7AppendPathMap d k).map_det]
  exact hp.map (g7AppendPathMap d k)

omit [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] in
theorem g7_paired_slot_data_readback
    (d : MvPolynomial (Fin m) K) {c : S ↪ I} {j : {i // i ∉ Set.range c}}
    (e : G7PairedOff j ≃ Fin k) (z : Fin m → K) (hd : eval z d ≠ 0) (y : I → K)
    (l : G7PairedOff j) :
    g7PathEval (g7PairedSlotPolynomial d k)
      (Fin.addCases z (fun i => y (e.symm i).val.val))
      (by rwa [g7PairedSlotPolynomial, g7_append_old_parameters])
      (g7PairedSlotVar d e l) = y l.val.val := by
  unfold g7PairedSlotVar
  rw [g7_append_new_slot_value d z _ hd]
  simp

#print axioms g7_paired_slot_det
#print axioms g7_paired_slot_data_readback
end RectangularH3.ThirdG9
