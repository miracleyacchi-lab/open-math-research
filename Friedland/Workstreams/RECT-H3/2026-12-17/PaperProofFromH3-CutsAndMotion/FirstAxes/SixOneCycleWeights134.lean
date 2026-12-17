import SixOneRootRadii134
import SixOneCycleDet134

/-! Realize the prescribed radius with the product of the actual edge
weights on one transitive block. Only one physical weight needs changing. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Polynomial Matrix
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

omit [Nonempty I] in
private theorem sign_smul_C_mul (σ : Equiv.Perm I) (q : ℂ) (n : ℕ) :
    Equiv.Perm.sign σ • (C q * X^n) = C (Equiv.Perm.sign σ • q) * X^n := by
  simp [Units.smul_def,zsmul_eq_mul,map_mul,mul_assoc]

theorem binH_weight_for_radius (σ : Equiv.Perm I) (ho : OrbitAll σ)
    (hfix : ∀ i, σ i≠i) (e : I → ℕ) {r : ℝ} (hr : 0<r) :
    ∃ u : I → ℂ, (∀ j, u j≠0) ∧
      (binH σ u e).det =
        C (-((r:ℂ)^(∑ j,e j))⁻¹)*radiusFactor r (∑ j,e j) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  let κ : ℂ := -((r:ℂ)^(∑ j,e j))⁻¹
  have hκ : κ≠0 := neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ (by exact_mod_cast hr.ne')))
  let u (j : I) := if j=i then (Equiv.Perm.sign σ)⁻¹ • κ else 1
  have huv : ∀ j, u j≠0 := by
    intro j
    by_cases hj : j=i
    · have hh : (Equiv.Perm.sign σ)⁻¹ • κ≠0 := by
        intro he
        have h := congrArg (fun x : ℂ => Equiv.Perm.sign σ • x) he
        simp [smul_smul] at h
        exact hκ h
      change (if j=i then (Equiv.Perm.sign σ)⁻¹ • κ else 1) ≠ 0
      rw [if_pos hj]
      exact hh
    · simp [u,hj]
  have hp : (∏ j, u j) = (Equiv.Perm.sign σ)⁻¹ • κ := by
    simp only [u, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  refine ⟨u,huv,?_⟩
  rw [binH_single_cycle_det σ ho hfix, hp, sign_smul_C_mul, smul_smul, mul_inv_cancel, one_smul]
  exact radiusFactor_normalized hr _

#print axioms binH_weight_for_radius
end
end RectangularH3.FirstAxes.SixOne
