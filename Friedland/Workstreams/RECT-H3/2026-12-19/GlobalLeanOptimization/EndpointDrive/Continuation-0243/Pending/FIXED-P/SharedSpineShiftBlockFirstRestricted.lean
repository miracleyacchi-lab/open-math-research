import SharedSpineShiftBlockFixedFirstRows
import SharedSpineFixedPLiteralDirectness

namespace RectangularH3.SharedSpine
open Module Matrix LinearMap
variable {K D V : Type} [Field K] [Fintype D] [DecidableEq D]
  [AddCommGroup V] [Module K V]
set_option maxHeartbeats 900000 in
theorem fixed_first_literal_restrictions_independent {t : ℕ}
    (n : D → ℕ) (e : V ≃ₗ[K] BatchCoreInput K n)
    (lam : Fin t → K) (hlam : Function.Injective lam) (hlen : ∀ g, t ≤ n g+1) :
    LinearIndependent K (fun p : D × Fin t =>
      (fixedFirstLiteralFrame n e (lam p.2) p.1).comp (LinearMap.inl K V (D → K))) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a ha p
  have hp : ∀ i, a (p.1,i) = 0 := by
    let M := Matrix.vandermonde lam
    have hM : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hlam))
    apply Fintype.linearIndependent_iff.mp (Matrix.linearIndependent_rows_of_isUnit hM)
    funext j
    let j' : Fin (n p.1+1) := Fin.castLE (hlen p.1) j
    let w : BatchCoreInput K n := Pi.single p.1 (Pi.single j' 1)
    have hz := LinearMap.congr_fun ha (e.symm w)
    have he (q : D × Fin t) :
        ((fixedFirstLiteralFrame n e (lam q.2) q.1).comp (LinearMap.inl K V (D → K))) (e.symm w) =
          if q.1 = p.1 then lam q.2 ^ j.val else 0 := by
      change batchLiteralCovector n (lam q.2) q.1 ((batchCoreSplit n).symm (e (e.symm w),0)) = _
      rw [e.apply_symm_apply, ← batchCoreSplit_F0 n w,LinearEquiv.symm_apply_apply]
      rcases q with ⟨g,i⟩
      by_cases hg : g = p.1
      · subst g
        simp [batchLiteralCovector,batchCoreF0,blockF0,w,j',Fintype.linearCombination_apply_single]
      · simp [batchLiteralCovector,batchCoreF0,w,hg]
    have hz' : (∑ q : D × Fin t, a q * (if q.1 = p.1 then lam q.2 ^ j.val else 0)) = 0 := by
      change (∑ q : D × Fin t, a q •
        ((fixedFirstLiteralFrame n e (lam q.2) q.1).comp (LinearMap.inl K V (D → K)))) (e.symm w) = _ at hz
      have hv := hz
      simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,he,LinearMap.zero_apply] at hv
      exact hv
    rw [Fintype.sum_prod_type,Finset.sum_eq_single p.1] at hz'
    · simpa only [if_true,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,M,
        Matrix.row,Matrix.vandermonde_apply] using hz'
    · intro g _ hg
      simp [hg]
    · simp
  exact hp p.2

#print axioms fixed_first_literal_restrictions_independent
end RectangularH3.SharedSpine
