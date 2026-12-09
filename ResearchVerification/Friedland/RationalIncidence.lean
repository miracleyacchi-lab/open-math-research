import Mathlib

/-! A strict lower-dimensional rational chart cannot cover the affine
parameter space. Work in the localization of a polynomial ring at
the actual nonzero denominator, so specialization is valid at every
allowed parameter. This is a reusable algebraic incidence interface:
the individual rank-stratum charts still have to be constructed. -/

namespace ResearchVerification.Friedland.RationalIncidence

open MvPolynomial Algebra
open scoped BigOperators

/-- Evaluation of a rational chart is an algebra homomorphism on its
actual denominator-nonzero domain. -/
noncomputable def specialize {I : Type} (D : MvPolynomial I ℂ)
    (x : I → ℂ) (hx : eval x D ≠ 0) :
    Localization.Away D →ₐ[ℂ] ℂ :=
  IsLocalization.Away.liftAlgHom D (f:=MvPolynomial.aeval x)
    (isUnit_iff_ne_zero.mpr (by simpa [MvPolynomial.aeval_eq_eval] using hx))

/-- A principal localization of a multivariate polynomial ring has
the same transcendence degree. -/
theorem localization_trdeg {I : Type} (D : MvPolynomial I ℂ) (hD : D ≠ 0) :
    trdeg ℂ (Localization.Away D)=Cardinal.mk I := by
  let A := MvPolynomial I ℂ
  let L := Localization.Away D
  let : IsDomain L := IsLocalization.Away.isDomain L hD
  let : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr
    (IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors hD))
  have hAlg : Algebra.IsAlgebraic A L :=
    IsLocalization.isAlgebraic L (Submonoid.powers D)
  change trdeg ℂ L=Cardinal.mk I
  rw [← trdeg_add_eq ℂ A, trdeg_eq_zero_iff.mpr hAlg,add_zero]
  simp [A]

/-- Exact algebraic exclusion of one lower-dimensional rational chart.
No topological approximation or numerical dimension assumption. -/
theorem chart_relation {I J : Type} [Fintype I] [Fintype J]
    (D : MvPolynomial I ℂ) (hD : D ≠ 0)
    (F : J → Localization.Away D)
    (hd : Fintype.card I<Fintype.card J) :
    ∃ P : MvPolynomial J ℂ, P ≠ 0 ∧
      ∀ (x : I → ℂ) (hx : eval x D ≠ 0),
        eval (fun j => specialize D x hx (F j)) P=0 := by
  classical
  have hn : ¬ AlgebraicIndependent ℂ F := by
    intro h
    have hc := h.cardinalMk_le_trdeg
    rw [localization_trdeg D hD] at hc
    have H : Fintype.card J ≤ Fintype.card I := by
      simpa [Cardinal.mk_fintype] using hc
    omega
  rw [algebraicIndependent_iff] at hn
  push Not at hn
  obtain ⟨P,ha,hP⟩ := hn
  refine ⟨P,hP,?_⟩
  intro x hx
  let e := specialize D x hx
  have he : e.comp (MvPolynomial.aeval F) =
      MvPolynomial.aeval (fun j => e (F j)) := by
    ext j
    simp
  have H := DFunLike.congr_fun he P
  change e (MvPolynomial.aeval F P) =
    MvPolynomial.aeval (fun j => e (F j)) P at H
  rw [ha,map_zero] at H
  simpa only [MvPolynomial.aeval_eq_eval,e] using H.symm

/-- Finite unions of lower-dimensional rational charts are excluded
by a single nonzero polynomial, even when the parameter counts vary. -/
theorem finite_chart_relation {K J : Type} [Fintype K] [Fintype J]
    (I : K → Type) [∀ k, Fintype (I k)]
    (D : ∀ k, MvPolynomial (I k) ℂ)
    (hD : ∀ k, D k ≠ 0)
    (F : ∀ k, J → Localization.Away (D k))
    (hd : ∀ k, Fintype.card (I k)<Fintype.card J) :
    ∃ P : MvPolynomial J ℂ, P ≠ 0 ∧
      ∀ (k : K) (x : I k → ℂ) (hx : eval x (D k) ≠ 0),
        eval (fun j => specialize (D k) x hx (F k j)) P=0 := by
  classical
  choose Q hQ hzero using fun k => chart_relation (D k) (hD k) (F k) (hd k)
  refine ⟨∏ k,Q k,Finset.prod_ne_zero_iff.mpr (fun k _ => hQ k),?_⟩
  intro k x hx
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ k)
  exact hzero k x hx

/-- The common complement has a genuine complex parameter tuple. -/
theorem exists_avoiding_charts {K J : Type} [Fintype K] [Fintype J]
    (I : K → Type) [∀ k, Fintype (I k)]
    (D : ∀ k, MvPolynomial (I k) ℂ)
    (hD : ∀ k, D k ≠ 0)
    (F : ∀ k, J → Localization.Away (D k))
    (hd : ∀ k, Fintype.card (I k)<Fintype.card J) :
    ∃ y : J → ℂ,
      ∀ (k : K) (x : I k → ℂ) (hx : eval x (D k) ≠ 0),
        y ≠ (fun j => specialize (D k) x hx (F k j)) := by
  obtain ⟨P,hP,hzero⟩ := finite_chart_relation I D hD F hd
  have hy : ∃ y : J → ℂ,eval y P ≠ 0 := by
    by_contra! h
    apply hP
    apply MvPolynomial.funext
    intro y
    rw [h y,map_zero]
  obtain ⟨y,hy⟩ := hy
  refine ⟨y,?_⟩
  intro k x hx h
  rw [h] at hy
  exact hy (hzero k x hx)

#print axioms localization_trdeg
#print axioms chart_relation
#print axioms exists_avoiding_charts

end ResearchVerification.Friedland.RationalIncidence
