import FortyEightMinorLP
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Complex.BigOperators

/-! Exact Plücker balancing by independent nonzero row scalings.
The output is expressed by finitely many weak inequalities and
equalities, not a full-spark assertion at the boundary. -/
namespace RectangularH3.FortyEight
open Matrix
noncomputable section
variable {n N : ℕ}

def minorDet (A : Matrix (Fin N) (Fin n) ℂ) (t : Fin n ↪ Fin N) : ℂ :=
  (A.submatrix t id).det

def MaximalBases (A : Matrix (Fin N) (Fin n) ℂ) : Prop :=
  (∀ t, Complex.normSq (minorDet A t) ≤ 1) ∧
    ∀ S : Finset (Fin N), ∃ t : Fin n ↪ Fin N, Complex.normSq (minorDet A t) = 1 ∧
       N * (selected S t).card ≤ n * S.card

def scaleRows (r : Fin N → ℂ) (A : Matrix (Fin N) (Fin n) ℂ) :=
  Matrix.of (fun i j => r i * A i j)

theorem scaled_minor (A : Matrix (Fin N) (Fin n) ℂ) (t : Fin n ↪ Fin N)
    (h : minorDet A t ≠ 0) (d : Fin N → ℝ) :
    Complex.normSq (minorDet (scaleRows (fun i => Real.exp (d i / 2)) A) t) =
    Real.exp (Real.log (Complex.normSq (minorDet A t)) + ∑ i, d (t i)) := by
  have hm : minorDet (scaleRows (fun i => Real.exp (d i / 2)) A) t =
      (∏ i, (Real.exp (d (t i) / 2) : ℂ)) * minorDet A t :=
    Matrix.det_mul_column _ (A.submatrix t id)
  rw [hm,Complex.normSq_mul,map_prod,Real.exp_add,Real.exp_log
    (Complex.normSq_pos.mpr h),Real.exp_sum,mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Complex.normSq_ofReal,← Real.exp_add,add_halves]

theorem balance_maximal_bases (A : Matrix (Fin N) (Fin n) ℂ)
    (hn : 0 < n) (hnN : n ≤ N) (h : ∀ t, minorDet A t ≠ 0) :
    ∃ r : Fin N → ℂ, (∀ i, r i ≠ 0) ∧ MaximalBases (scaleRows r A) := by
  obtain ⟨d,hd,hb⟩ := balanced_minor_logs hn hnN
    (fun t => Real.log (Complex.normSq (minorDet A t)))
  refine ⟨fun i => Real.exp (d i / 2),?_,?_,?_⟩
  · intro i
    exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  · intro t
    rw [scaled_minor A t (h t) d]
    exact Real.exp_le_one_iff.mpr (hd t)
  · intro S
    obtain ⟨t,ht,hc⟩ := hb S
    refine ⟨t,?_,hc⟩
    rw [scaled_minor A t (h t) d,ht,Real.exp_zero]

#print axioms scaled_minor
#print axioms balance_maximal_bases
end
end RectangularH3.FortyEight
