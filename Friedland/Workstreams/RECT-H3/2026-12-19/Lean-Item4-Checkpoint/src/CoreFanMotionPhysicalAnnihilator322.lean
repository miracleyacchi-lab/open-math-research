import CoreFanMotionLiteralWord318
import CoreFanMotionReadout293

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap RectangularH3.Projective.MotionLift
noncomputable section

private def pairTest322 {V : Type*} [Fintype V] (w : V → ℂ) : (V → ℂ) →ₗ[ℂ] ℂ :=
  ∑ v, w v • LinearMap.proj v

private theorem pairTest_apply322 {V : Type*} [Fintype V] (w z : V → ℂ) :
    pairTest322 w z=∑ v, w v*z v := by
  simp [pairTest322,LinearMap.sum_apply,smul_eq_mul]

/-- All tests of a word column are inherited directly from its fixed
pair annihilator basis, including annihilation of every marked radial. -/
theorem actual_pair_column_test322 {R V : Type*} [Fintype R] [Fintype V]
    {C : R → Type*} [∀ i, Fintype (C i)]
    (B : (i : R) → C i → V → ℂ) (f : Matrix ((i : R) × C i) Unit ℂ)
    (i : R) (w : V → ℂ) (h : ∀ j, ∑ v,w v*B i j v=0) :
    ∑ v,w v*(pairValues B f) v i=0 := by
  have hb (j : C i) : B i j∈LinearMap.ker (pairTest322 w) := by
    rw [LinearMap.mem_ker,pairTest_apply322]
    exact h j
  classical
  let S (j : R) : Submodule ℂ (V → ℂ) := if _ : j=i then LinearMap.ker (pairTest322 w) else ⊤
  have hS (j : R) (b : C j) : B j b∈S j := by
    by_cases hji : j=i
    · subst j
      simpa [S] using hb b
    · simp [S,hji]
  have hh := pairValues_in_annihilator B f S hS i
  have hh' : (pairValues B f).col i ∈ LinearMap.ker (pairTest322 w) := by
    simpa [S] using hh
  have hh'' := LinearMap.mem_ker.mp hh'
  rw [pairTest_apply322] at hh''
  exact hh''

#print axioms actual_pair_column_test322
end
end RectangularH3.FortyEight.SmallWide
