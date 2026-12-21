import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Algebraic.Basic

namespace RectangularH3.ThirdG9
open MvPolynomial Algebra Cardinal

variable {K : Type*} [Field K]

/-- A common denominator records the actual open domain of a rational chart.
The relation is obtained prior to evaluation, hence valid on every
specialization that keeps that denominator nonzero. -/
theorem donor_chart_relation {m n : Nat} (hmn : m < n)
    (d : MvPolynomial (Fin m) K) (hd : d ≠ 0)
    (f : Fin n → Localization.Away d) :
    ∃ P : MvPolynomial (Fin n) K, P ≠ 0 ∧ aeval f P = 0 := by
  classical
  let R := MvPolynomial (Fin m) K
  let S := Localization.Away d
  let _ : IsDomain S := Localization.Away.isDomain hd
  let _ : FaithfulSMul R S :=
    (faithfulSMul_iff_algebraMap_injective R S).mpr
      (IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hd))
  let _ : Algebra.IsAlgebraic R S := IsLocalization.isAlgebraic S (Submonoid.powers d)
  have htd : trdeg K S = (m : Cardinal) := by
    rw [← trdeg_add_eq K R, (show trdeg R S = 0 from trdeg_eq_zero), add_zero]
    change trdeg K (MvPolynomial (Fin m) K) = (m : Cardinal)
    rw [MvPolynomial.trdeg_of_isDomain]
    simp
  by_contra! h
  have hi : AlgebraicIndependent K f := by
    rw [algebraicIndependent_iff]
    intro p hp
    by_contra hn
    exact h p hn hp
  have le := hi.lift_cardinalMk_le_trdeg
  rw [htd] at le
  have hle : n ≤ m := by simpa using le
  exact (Nat.not_le_of_lt hmn) hle

/-- The chart relation applies to the actual point in the chart domain,
rather than to a different field or independently sampled coordinates. -/
theorem donor_chart_specialization {m n : Nat}
    (d : MvPolynomial (Fin m) K) (f : Fin n → Localization.Away d)
    (P : MvPolynomial (Fin n) K) (hP : aeval f P = 0)
    (t : Fin m → K) (ht : eval t d ≠ 0) :
    eval (fun j => (IsLocalization.Away.liftAlgHom (S := Localization.Away d) d
      (f := aeval t) (isUnit_iff_ne_zero.mpr ht)) (f j)) P = 0 := by
  let g : Localization.Away d →ₐ[K] K :=
    IsLocalization.Away.liftAlgHom d (f := aeval t) (isUnit_iff_ne_zero.mpr ht)
  have hg := congrArg g hP
  rw [map_zero] at hg
  change aeval (fun j => g (f j)) P = 0
  rw [← MvPolynomial.comp_aeval_apply]
  exact hg

/-- All recipients may be included in the same finite chart index. A single
nonzero polynomial vanishes on every bad configuration in the covered charts. -/
theorem donor_finite_chart_projection {C : Type*} [Fintype C] {n : Nat}
    (m : C → Nat) (hm : ∀ c, m c < n)
    (d : ∀ c, MvPolynomial (Fin (m c)) K) (hd : ∀ c, d c ≠ 0)
    (f : ∀ c, Fin n → Localization.Away (d c)) :
    ∃ P : MvPolynomial (Fin n) K, P ≠ 0 ∧
      ∀ (c : C) (t : Fin (m c) → K) (ht : eval t (d c) ≠ 0),
        eval (fun j => (IsLocalization.Away.liftAlgHom (S := Localization.Away (d c)) (d c)
          (f := aeval t) (isUnit_iff_ne_zero.mpr ht)) (f c j)) P = 0 := by
  classical
  choose p hp hz using fun c => donor_chart_relation (hm c) (d c) (hd c) (f c)
  refine ⟨∏ c, p c, Finset.prod_ne_zero_iff.mpr (fun c _ => hp c), ?_⟩
  intro c t ht
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ c)
    (donor_chart_specialization (d c) (f c) (p c) (hz c) t ht)

#print axioms donor_chart_relation
#print axioms donor_chart_specialization
#print axioms donor_finite_chart_projection
end RectangularH3.ThirdG9
