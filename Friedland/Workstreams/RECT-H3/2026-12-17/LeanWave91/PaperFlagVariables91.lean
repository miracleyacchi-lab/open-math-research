import PaperPhysicalFlag89
import Mathlib.Algebra.MvPolynomial.Eval

/-! Use actual nonpivot entries as polynomial variables. Pivot entries
remain literal constants and contribute no independent coefficients. -/
namespace RectangularH3.Paper
open Matrix MvPolynomial
open scoped Matrix
variable {K V I J : Type} [Field K] [Fintype J] [DecidableEq J]

noncomputable def pivotVariables91 (e : J ↪ I)
    (slot : {i : I // i ∉ Set.range e} × J → V) :
    Matrix I J (MvPolynomial V K) := by
  classical
  exact fun i j => if h : i ∈ Set.range e then (C ((1 : Matrix J J K) (Classical.choose h) j) : MvPolynomial V K)
    else X (slot (⟨i,h⟩,j))

theorem pivot_variables_eval91 (e : J ↪ I)
    (slot : {i : I // i ∉ Set.range e} × J → V) (x : V → K) :
    (pivotVariables91 (K:=K) e slot).map (aeval x : MvPolynomial V K →ₐ[K] K) = pivotGraph89 e (fun i j => x (slot (i,j))) := by
  classical
  ext i j
  change aeval x (if h : i ∈ Set.range e then (C ((1 : Matrix J J K) (Classical.choose h) j) : MvPolynomial V K)
    else X (slot (⟨i,h⟩,j))) =
      (if h : i ∈ Set.range e then (1 : Matrix J J K) (Classical.choose h) j else x (slot (⟨i,h⟩,j)))
  by_cases hi : i ∈ Set.range e
  · simp only [dif_pos hi,aeval_C,Algebra.algebraMap_self, RingHom.id_apply]
  · simp only [dif_neg hi,aeval_X]

#print axioms pivot_variables_eval91
end RectangularH3.Paper
