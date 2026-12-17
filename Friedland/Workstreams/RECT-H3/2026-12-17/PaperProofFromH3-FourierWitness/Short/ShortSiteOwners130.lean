import ShortSite130
import FourierShortOwners129
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! Exact prospective short-site owner lists, ready for kernel-basis extension. -/
namespace RectangularH3.FortyEight.FourierShort
open scoped BigOperators
noncomputable section

variable {K H I : Type*} [Field K] [DecidableEq H]

theorem siteQ_onto (u lam : K) (alpha : H → I → K) (own : Option (H × I))
    (hu : u ≠ 0) (hlam : lam ≠ 0) : Function.Surjective (siteQ u lam alpha own) := by
  cases own with
  | none => exact noOwnQ_onto u lam hu hlam
  | some p => obtain ⟨h,i⟩ := p; exact ownQ_onto u lam (alpha h i) hu hlam h

def mainSiteOwners (u lam : K) : Fin 2 → V4 K × (H → K) :=
  ![(b lam, 0), (a (u/(u-lam)), 0)]

/-- Both prospective main owners (whichever are actually present) may be
    inserted into a kernel basis. No assertion of independence of abstract
    kernel planes or of any roster is needed. -/
theorem mainSiteOwners_in_kernel (u lam : K) (alpha : H → I → K)
    (hgap : u-lam ≠ 0) :
    ∀ i, mainSiteOwners (H := H) u lam i ∈ LinearMap.ker (siteQ u lam alpha none) := by
  intro i
  fin_cases i
  · change (twoLin u lam (b lam), (0 : H → K)) = 0
    rw [two_B_owner]
    rfl
  · change (twoLin u lam (a (u/(u-lam))), (0 : H → K)) = 0
    rw [two_A_owner u lam hgap]
    rfl

omit [DecidableEq H] in
theorem mainSiteOwners_independent (u lam : K) (hu : u ≠ 0) (hlam : lam ≠ 0)
    (hgap : u-lam ≠ 0) :
    LinearIndependent K (mainSiteOwners (H := H) u lam) := by
  have heta : u/(u-lam) ≠ 0 := div_ne_zero hu hgap
  have heta' : u/(u-lam) ≠ 1 := by
    intro h
    have he := (div_eq_iff hgap).mp h
    exact hlam (by linear_combination he)
  rw [Fintype.linearIndependent_iff]
  intro v hv
  simp only [Fin.sum_univ_two, mainSiteOwners, Matrix.cons_val_zero, Matrix.cons_val_one] at hv
  have hh := congrArg Prod.fst hv
  change (v 0) • b lam + (v 1) • a (u/(u-lam)) = 0 at hh
  obtain ⟨h₀,h₁⟩ := two_distinct_owner_coefficients _ _ _ _ hlam heta heta' hh
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

def solitaryOrdinaryOwner (lam : K) (alpha : H → I → K) (h : H) (i : I) :
    Fin 1 → V4 K × (H → K) :=
  fun _ => ordMark h (alpha h i) lam

theorem solitaryOrdinaryOwner_in_kernel (u lam : K) (alpha : H → I → K)
    (h : H) (i : I) :
    ∀ k, solitaryOrdinaryOwner lam alpha h i k ∈
      LinearMap.ker (siteQ u lam alpha (some (h,i))) := by
  intro k
  exact LinearMap.mem_ker.mpr (ordinary_owner_killed u lam (alpha h i) h)

theorem solitaryOrdinaryOwner_independent (lam : K) (alpha : H → I → K)
    (h : H) (i : I) :
    LinearIndependent K (solitaryOrdinaryOwner lam alpha h i) := by
  rw [Fintype.linearIndependent_iff]
  intro v hv k
  simp only [Fin.sum_univ_one, solitaryOrdinaryOwner] at hv
  have ht := (smul_eq_zero.mp hv).resolve_right (ordinary_owner_nonzero h (alpha h i) lam)
  fin_cases k
  exact ht

#print axioms siteQ_onto
#print axioms mainSiteOwners_in_kernel
#print axioms mainSiteOwners_independent
#print axioms solitaryOrdinaryOwner_in_kernel
#print axioms solitaryOrdinaryOwner_independent
end
end RectangularH3.FortyEight.FourierShort
