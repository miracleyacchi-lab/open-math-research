import SplitHeadGate159
import SplitNested158

namespace RectangularH3.SmallWide.Split160
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split159
noncomputable section

variable {V : Type*} {s b : ℕ}

def polyHead (E : Fin s ⊕ Fin (b-s) ≃ Fin b)
    (U : Matrix (Fin s) (Fin b) (MvPolynomial V ℂ)) :
    Matrix (Fin b) (Fin (b-s)) (MvPolynomial V ℂ) :=
  (clearedHead (U.submatrix id (fun i => E (.inl i)))
    (U.submatrix id (fun i => E (.inr i)))).submatrix E.symm id

theorem eval_polyHead (p : V → ℂ) (E : Fin s ⊕ Fin (b-s) ≃ Fin b)
    (U : Matrix (Fin s) (Fin b) (MvPolynomial V ℂ)) :
    (polyHead E U).map (eval p) = literalHeadQuotient E (U.map (eval p)) := by
  let A := U.submatrix id (fun i => E (.inl i))
  let B := U.submatrix id (fun i => E (.inr i))
  have hadj : A.adjugate.map (eval p) = (A.map (eval p)).adjugate :=
    (eval p).map_adjugate A
  ext i j
  change eval p (clearedHead A B (E.symm i) j) =
    clearedHead (A.map (eval p)) (B.map (eval p)) (E.symm i) j
  cases he : E.symm i with
  | inl t =>
    change eval p (-(A.adjugate * B) t j) =
      -((A.map (eval p)).adjugate * B.map (eval p)) t j
    rw [map_neg,← hadj]
    simp only [Matrix.mul_apply,map_sum,map_mul,Matrix.map_apply]
  | inr t =>
    change eval p (A.det * (1 : Matrix (Fin (b-s)) (Fin (b-s)) _) t j) =
      (A.map (eval p)).det * (1 : Matrix (Fin (b-s)) (Fin (b-s)) ℂ) t j
    rw [map_mul,(eval p).map_det]
    by_cases h : t=j <;> simp [Matrix.one_apply,h]

theorem eval_polyHead_split (p : V → ℂ) (E : Fin s ⊕ Fin (b-s) ≃ Fin b)
    (U : Matrix (Fin s) (Fin b) (MvPolynomial V ℂ))
    (hp : eval p (U.submatrix id (fun i => E (.inl i))).det ≠ 0) :
    QuotientSplit (U.map (eval p)) ((polyHead E U).map (eval p)) := by
  rw [eval_polyHead]
  apply literalHeadQuotient_split
  rw [RingHom.map_det,RingHom.mapMatrix_apply] at hp
  exact hp

#print axioms eval_polyHead_split
end
end RectangularH3.SmallWide.Split160
