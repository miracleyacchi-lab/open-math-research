import SmallWideCoreVariations149
import SmallWideCoreKernel149
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace RectangularH3.FortyEight.SmallWide
open scoped BigOperators
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p k : ℕ}

def coreQuotient152 (D : Blocks149 n q R p) : GlobalPair149 n p →ₗ[ℂ] (Out149 q → ℂ) where
  toFun u d := ∑ i, ∑ j, u i j * D.globalF i j d
  map_add' u v := by
    funext d
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c u := by
    funext d
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply]

/-- Dual to the quotient-coordinate gauge. Scalar matrix units suffice. -/
theorem gauge_columns_kernel152 (D : Blocks149 n q R p)
    (T : Fin p → Col149 n → Out149 q → ℂ)
    (hGauge : ∀ A : Out149 q → Out149 q → ℂ,
      (∑ i, ∑ j, ∑ d, T i j d * (∑ e, D.globalF i j e * A e d)) = 0)
    (d e : Out149 q) : coreQuotient152 D (fun i j => T i j d) e = 0 := by
  classical
  let A (x y : Out149 q) : ℂ := if x=e ∧ y=d then 1 else 0
  have hA (i : Fin p) (j : Col149 n) (y : Out149 q) :
      (∑ x, D.globalF i j x * A x y) = if y=d then D.globalF i j e else 0 := by
    by_cases hy : y=d
    · subst y
      simp [A, mul_ite]
    · simp [A, hy]
  have hB (i : Fin p) (j : Col149 n) :
      (∑ y, T i j y * (if y=d then D.globalF i j e else 0)) =
        T i j d * D.globalF i j e := by simp [mul_ite]
  have h := hGauge A
  simp_rw [hA,hB] at h
  exact h

/-- Expand the literal Grassmann cotangent in the true radial basis.
The unselected row equations and the selected self-annihilation
follow from the support and chart-cotangent equations on T. -/
theorem core_normalize152 (D : Blocks149 n q R p)
    (T : Fin p → Col149 n → Out149 q → ℂ)
    (hKer : LinearMap.ker (coreQuotient152 D) =
      Submodule.span ℂ (Set.range (literalRadial149 D)))
    (hGauge : ∀ A : Out149 q → Out149 q → ℂ,
      (∑ i, ∑ j, ∑ d, T i j d * (∑ e, D.globalF i j e * A e d)) = 0)
    (hOff : ∀ i : Fin p, k ≤ i.val → ∀ u d, T i u d = 0)
    (hSelf : ∀ i : Fin p, i.val < k → ∀ u j, ∑ d, T i u d * D.globalF i j d = 0) :
    ∃ β : Label149 R → Out149 q → ℂ,
      (∀ i u d, T i u d = rowSum149 D β i u d) ∧
      (∀ i : Fin p, k ≤ i.val → ∀ u d, rowSum149 D β i u d = 0) ∧
      (∀ i : Fin p, i.val < k → ∀ u j, ∑ d, rowSum149 D β i u d * D.globalF i j d = 0) := by
  classical
  have hT (d : Out149 q) : (fun i j => T i j d) ∈
      Submodule.span ℂ (Set.range (literalRadial149 D)) := by
    rw [← hKer]
    exact LinearMap.mem_ker.mpr (funext (gauge_columns_kernel152 D T hGauge d))
  choose B hB using fun d => (Submodule.mem_span_range_iff_exists_fun _).mp (hT d)
  have hEval (i : Fin p) (u : Col149 n) (d : Out149 q) :
      T i u d = rowSum149 D (fun l d => B d l) i u d := by
    have he := congrFun (congrFun (hB d) i) u
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (B d _),
      literalRadial149, rowSum149] using he.symm
  exact ⟨fun l d => B d l, hEval,
    fun i hi u d => (hEval i u d).symm.trans (hOff i hi u d),
    fun i hi u j => by simpa only [← hEval] using hSelf i hi u j⟩

#print axioms core_normalize152
end
end RectangularH3.FortyEight.SmallWide
