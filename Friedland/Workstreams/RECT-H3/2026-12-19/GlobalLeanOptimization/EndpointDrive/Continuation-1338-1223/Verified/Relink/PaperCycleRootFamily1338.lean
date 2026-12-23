import PaperCycleFactors1338
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
namespace RectangularH3.EvenDivisor
open Polynomial
open scoped BigOperators Classical
noncomputable section

/-- Distinct positive radii separate the actual root sets of the cycle
binomials. This implements the paper's choice of distinct β without
an assumed generic determinant. -/
def cycleRootPoly1338 {l : ℕ} (h : Fin l→ℕ) (j : Fin l) : ℂ[X] :=
  X^(h j)-C (((j.val+1 : ℕ) : ℂ)^(h j))

theorem cycleRoot_norm1338 {l : ℕ} (h : Fin l→ℕ) (j : Fin l)
    (hh : 0<h j) (t : ℂ) (ht : (cycleRootPoly1338 h j).eval t=0) :
    ‖t‖=((j.val+1 : ℕ) : ℝ) := by
  have hp : t^(h j)=((j.val+1 : ℕ) : ℂ)^(h j) := by
    simpa [cycleRootPoly1338,sub_eq_zero] using ht
  have hn := congrArg norm hp
  rw [norm_pow,norm_pow,Complex.norm_natCast] at hn
  exact (pow_left_inj₀ (norm_nonneg _) (Nat.cast_nonneg _) hh.ne').mp hn

theorem cycleRoot_pair_coprime1338 {l : ℕ} (h : Fin l→ℕ) (i j : Fin l)
    (hi:0<h i) (hj:0<h j) (hne:i≠j) :
    IsCoprime (cycleRootPoly1338 h i) (cycleRootPoly1338 h j) := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k:=ℂ) ℂ (cycleRootPoly1338 h i) (cycleRootPoly1338 h j)).mpr
  intro t
  by_cases h₁ : aeval t (cycleRootPoly1338 h i)=0
  · right
    intro h₂
    rw [Polynomial.coe_aeval_eq_eval] at h₁ h₂
    have hi' := cycleRoot_norm1338 h i hi t h₁
    have hj' := cycleRoot_norm1338 h j hj t h₂
    have eq : ((i.val+1 : ℕ) : ℝ)=((j.val+1 : ℕ) : ℝ) := hi'.symm.trans hj'
    apply hne
    apply Fin.ext
    exact Nat.add_right_cancel (Nat.cast_injective eq)
  · exact Or.inl h₁

theorem cycleRoot_family1338 {l : ℕ} (s : Finset (Fin l)) (h : Fin l→ℕ)
    (hh : ∀ j∈s,0<h j) :
    (∏ j∈s,cycleRootPoly1338 h j).Separable ∧
    (∏ j∈s,cycleRootPoly1338 h j).natDegree=∑ j∈s,h j ∧
    (∏ j∈s,cycleRootPoly1338 h j).eval 0≠0 := by
  classical
  refine ⟨?_,?_,?_⟩
  · apply Polynomial.separable_prod'
    · intro i hi j hj hne
      exact cycleRoot_pair_coprime1338 h i j (hh i hi) (hh j hj) hne
    · intro j hj
      apply Polynomial.separable_X_pow_sub_C
      · exact_mod_cast (hh j hj).ne'
      · exact pow_ne_zero _ (by exact_mod_cast (show j.val+1≠0 by omega))
  · rw [Polynomial.natDegree_prod]
    · apply Finset.sum_congr rfl
      intro j _
      exact natDegree_X_pow_sub_C
    · intro j hj
      exact X_pow_sub_C_ne_zero (hh j hj) _
  · rw [Polynomial.eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have h₀ : ((j.val+1 : ℕ):ℂ)≠0 := by exact_mod_cast (show j.val+1≠0 by omega)
    rw [cycleRootPoly1338,eval_sub,eval_pow,eval_X,eval_C,zero_pow (hh j hj).ne',zero_sub]
    exact neg_ne_zero.mpr (pow_ne_zero _ h₀)

#print axioms cycleRoot_family1338
end
end RectangularH3.EvenDivisor
