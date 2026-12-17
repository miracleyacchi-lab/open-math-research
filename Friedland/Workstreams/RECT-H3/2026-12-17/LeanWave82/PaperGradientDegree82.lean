import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finsupp.Multiset

/-! Nonconstant polynomials in characteristic zero have a nonzero
partial derivative, and every nonzero partial derivative lowers degree. -/
namespace RectangularH3.Paper
open MvPolynomial Finsupp
universe u
variable {K J : Type u} [Field K] [CharZero K]

theorem all_partials_zero82 (p : MvPolynomial J K)
    (h : ∀ j, pderiv j p=0) : p = C (coeff 0 p) := by
  classical
  apply MvPolynomial.ext
  intro m
  by_cases hm : m=0
  · subst m
    simp
  · have hn : ∃ i, m i ≠ 0 := by
      by_contra! hn
      exact hm (Finsupp.ext fun i => hn i)
    obtain ⟨i,hi⟩ := hn
    have hc := coeff_pderiv (i:=i) p (m-single i 1)
    rw [h i,coeff_zero,sub_add_single_one_cancel hi] at hc
    let k := (m-Finsupp.single i 1 : J →₀ ℕ) i
    have hcast : (k : K)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
    have he : coeff m p = 0 := (mul_eq_zero.mp hc.symm).resolve_right hcast
    simp [coeff_C,Ne.symm hm,he]

omit [CharZero K] in
theorem derivative_degree_lt82 (p : MvPolynomial J K) (i : J) (hq : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have hb (m : J →₀ ℕ) (hm : m ∈ (pderiv i p).support) :
      (Finsupp.toMultiset m).card + 1 ≤ p.totalDegree := by
    have hc : coeff (m+single i 1) p ≠ 0 := by
      intro hz
      have hne := MvPolynomial.mem_support_iff.mp hm
      rw [coeff_pderiv,hz,zero_mul] at hne
      exact hne rfl
    have he := le_totalDegree (p:=p) (MvPolynomial.mem_support_iff.mpr hc)
    change Finsupp.sum (m + single i 1) (fun _ e => id e) ≤ p.totalDegree at he
    rw [← Finsupp.card_toMultiset, Finsupp.toMultiset_add, Multiset.card_add,
      Finsupp.toMultiset_single] at he
    simpa using he
  obtain ⟨m,hm⟩ := support_nonempty.mpr hq
  have hp : 0<p.totalDegree := (Nat.zero_lt_succ _).trans_le (hb m hm)
  rw [totalDegree_eq]
  exact (Finset.sup_le fun k hk => Nat.le_sub_one_of_lt (hb k hk)).trans_lt
    (Nat.sub_lt hp (by decide))

#print axioms all_partials_zero82
#print axioms derivative_degree_lt82
end RectangularH3.Paper
