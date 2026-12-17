import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.ToLin
open scoped Polynomial BigOperators
namespace RectangularH3.Paper.SmallSeam
noncomputable def triSeed68 (b h : ℕ) (c : ℂ) : Matrix (Fin b) (Fin b) ℂ :=
  Matrix.of fun i j => (if i=j then (j.val:ℂ)+c else 0) +
    (if i.val=j.val+h then 1 else 0)

theorem triSeed_diag68 {b h : ℕ} (hh : 0<h) (c : ℂ) (i : Fin b) :
    triSeed68 b h c i i=(i.val:ℂ)+c := by
  simp [triSeed68, Nat.ne_of_gt hh]

theorem triSeed_lower68 (b h : ℕ) (c : ℂ) : (triSeed68 b h c).IsLowerTriangular := by
  intro i j hij
  change i.val<j.val at hij
  have hn : i≠j := by intro he; subst j; exact (Nat.lt_irrefl _) hij
  have hn' : i.val≠j.val+h := by omega
  simp [triSeed68,hn,hn']

theorem triSeed_det68 {b h : ℕ} (hh : 0<h) : (triSeed68 b h 2).det≠0 := by
  rw [Matrix.det_of_isLowerTriangular _ (triSeed_lower68 b h 2)]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [triSeed_diag68 hh]
  norm_cast

theorem triSeed_charpoly68 {b h : ℕ} (hh : 0<h) (c : ℂ) :
    (triSeed68 b h c).charpoly=∏ i : Fin b, (Polynomial.X-Polynomial.C ((i.val:ℂ)+c)) := by
  calc
    _ = (triSeed68 b h c).transpose.charpoly := (Matrix.charpoly_transpose _).symm
    _ = _ := by
      have hT := Matrix.charpoly_of_isUpperTriangular (triSeed68 b h c).transpose
        (triSeed_lower68 b h c).transpose
      simpa only [Matrix.transpose_apply,triSeed_diag68 hh] using hT

theorem triSeed_sub_one68 (b h : ℕ) : triSeed68 b h 2-1=triSeed68 b h 1 := by
  ext i j
  by_cases he : i=j
  · subst j
    simp [triSeed68]
    ring
  · simp [triSeed68,he]

theorem triSeed_separable68 {b h : ℕ} (hh : 0<h) (c : ℂ) :
    (triSeed68 b h c).charpoly.Separable := by
  rw [triSeed_charpoly68 hh]
  apply Polynomial.separable_prod_X_sub_C_iff.mpr
  intro i j hij
  apply Fin.ext
  exact_mod_cast add_right_cancel hij
#print axioms triSeed_separable68
#print axioms triSeed_det68
#print axioms triSeed_charpoly68
#print axioms triSeed_sub_one68
end RectangularH3.Paper.SmallSeam
