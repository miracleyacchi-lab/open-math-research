import SplitLiteralMatrix159
import LiteralQuotient154

namespace RectangularH3.SmallWide.Split159
open Matrix MvPolynomial
noncomputable section

variable {r b k : ℕ}
abbrev RawVar (r b : ℕ) := Fin r × Fin b

def rawPoly (i : Fin r) (j : Fin b) : MvPolynomial (RawVar r b) ℂ := X (i,j)

def markedPivot (rows : Fin k ↪ Fin r) (cols : Fin k ↪ Fin b) :
    Matrix (Fin k) (Fin k) (MvPolynomial (RawVar r b) ℂ) :=
  fun i j => rawPoly (rows i) (cols j)

/-- A head gate has an explicit canonical specialization on the same
raw variables, independent of other receivers' local witnesses. -/
theorem markedPivot_nonzero (rows : Fin k ↪ Fin r) (cols : Fin k ↪ Fin b) :
    (markedPivot rows cols).det ≠ 0 := by
  classical
  let z : RawVar r b → ℂ := fun p =>
    if ∃ i : Fin k,rows i=p.1 ∧ cols i=p.2 then 1 else 0
  have hh : (markedPivot rows cols).map (eval z)=1 := by
    ext i j
    simp only [markedPivot,Matrix.map_apply,rawPoly,eval_X]
    change (if ∃ u : Fin k, rows u=rows i ∧ cols u=cols j then (1:ℂ) else 0) =
      (1 : Matrix (Fin k) (Fin k) ℂ) i j
    by_cases he : i=j
    · subst j
      simp
    · simp [he]
  intro h0
  have h := congrArg (eval z) h0
  rw [map_zero,RingHom.map_det,RingHom.mapMatrix_apply,hh,Matrix.det_one] at h
  exact one_ne_zero h

#print axioms markedPivot_nonzero
end
end RectangularH3.SmallWide.Split159
