import PaperOppPack80
import Mathlib.Algebra.MvPolynomial.Funext

namespace RectangularH3.Paper
noncomputable section
open MvPolynomial
variable {K I J L : Type*} [Field K] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] [Fintype L] [DecidableEq L]

/-- Same parameter ring for all choices of the physical owner label. -/
abbrev OwnerVars81 (L I J : Type*) := (L × I) ⊕ (L × J)

def ownerPack81 : Matrix (I × J) L (MvPolynomial (OwnerVars81 L I J) K) :=
  fun p r => X (.inl (r,p.1)) * X (.inr (r,p.2))

def ownerMinor81 (i : I) (j : J) (e : L ≃ OppLabel80 i j) :
    Matrix L L (MvPolynomial (OwnerVars81 L I J) K) :=
  (ownerPack81 (K := K)).submatrix (fun r => oppCells79 i j (e r)) id

/-- The factor coordinates are literal entries of the verified rank-one witness. -/
def ownerPoint81 (i : I) (j : J) (e : L ≃ OppLabel80 i j) :
    OwnerVars81 L I J → K :=
  Sum.elim (fun a => oppX80 i j (e a.1) a.2) (fun a => oppY80 i j (e a.1) a.2)

omit [Fintype I] [Fintype J] [Fintype L] in
theorem ownerMinor_eval81 (i : I) (j : J) (e : L ≃ OppLabel80 i j) :
    (ownerMinor81 (K := K) i j e).map (eval (ownerPoint81 i j e)) = 1 := by
  ext r t
  let z := ownerPoint81 (K := K) i j e
  let p := oppCells79 i j (e r)
  change eval z (X (.inl (t,p.1)) * X (.inr (t,p.2))) = _
  rw [map_mul, eval_X, eval_X]
  change oppPack80 i j p (e t) = _
  have hm := congrFun (congrFun (oppPack_minor80 (K := K) i j) (e r)) (e t)
  change oppPack80 i j p (e t) = (1 : Matrix (OppLabel80 i j) (OppLabel80 i j) K) (e r) (e t) at hm
  simpa only [Matrix.one_apply, e.injective.eq_iff] using hm

omit [Fintype I] [Fintype J] in
theorem ownerDet_eval81 (i : I) (j : J) (e : L ≃ OppLabel80 i j) :
    eval (ownerPoint81 (K := K) i j e) (ownerMinor81 i j e).det = 1 := by
  let z := ownerPoint81 (K := K) i j e
  let A := ownerMinor81 (K := K) i j e
  calc
    eval z A.det = (A.map (eval z)).det := (eval z).map_det A
    _ = 1 := by rw [ownerMinor_eval81, Matrix.det_one]

omit [Fintype I] [Fintype J] in
theorem ownerDet_ne_zero81 (i : I) (j : J) (e : L ≃ OppLabel80 i j) :
    (ownerMinor81 (K := K) i j e).det ≠ 0 := by
  intro h
  have he := ownerDet_eval81 (K := K) i j e
  rw [h, map_zero] at he
  exact zero_ne_one he

#print axioms ownerMinor_eval81
#print axioms ownerDet_ne_zero81
end
end RectangularH3.Paper
