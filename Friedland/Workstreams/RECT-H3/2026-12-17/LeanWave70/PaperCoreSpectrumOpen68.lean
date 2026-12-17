import PaperArcSolve65
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
open scoped Polynomial
namespace RectangularH3.Paper
open RectangularH3.PaperArc65
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def sepMatrixGuard68 (M : Matrix ι ι ℂ[X]) : ℂ[X] :=
  M.charpoly.resultant M.charpoly.derivative (Fintype.card ι) (Fintype.card ι-1)

theorem sepMatrixGuard_eval68 (M : Matrix ι ι ℂ[X]) (t : ℂ) :
    (sepMatrixGuard68 M).eval t≠0 ↔ (evalM t M).charpoly.Separable := by
  let e := Polynomial.evalRingHom t
  let p := M.charpoly
  let q := (evalM t M).charpoly
  let n := Fintype.card ι
  have hc : q=p.map e := Matrix.charpoly_map M e
  have hd : q.derivative=p.derivative.map e := by rw [hc,Polynomial.derivative_map]
  have hq : q.natDegree=n := Matrix.charpoly_natDegree_eq_dim _
  have hqd : q.derivative.natDegree=n-1 := by rw [Polynomial.natDegree_derivative,hq]
  have he : e (p.resultant p.derivative n (n-1))=q.resultant q.derivative := by
    calc
      _=q.resultant q.derivative n (n-1) := by
        rw [← Polynomial.resultant_map_map,← hc,← hd]
      _=_ := by simp only [hq,hqd]
  change e (p.resultant p.derivative n (n-1))≠0 ↔ q.Separable
  have hm : q.Monic := Matrix.charpoly_monic _
  rw [he,← isUnit_iff_ne_zero,Polynomial.isUnit_resultant_iff_isCoprime hm,
    ← Polynomial.separable_def]
end
#print axioms sepMatrixGuard_eval68
end RectangularH3.Paper
