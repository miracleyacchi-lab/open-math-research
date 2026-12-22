import SharedSpineFixedFirstLiteralCoordinate1616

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
    apply batch_literal_vandermonde_coefficients1616 lam hlam
    intro j
    let j' : Fin (n p.1+1) := Fin.castLE (hlen p.1) j
    let w : BatchCoreInput K n := Pi.single p.1 (Pi.single j' 1)
    have hz := LinearMap.congr_fun ha (e.symm w)
    have he (q : D × Fin t) :
        ((fixedFirstLiteralFrame n e (lam q.2) q.1).comp (LinearMap.inl K V (D → K))) (e.symm w) =
          if q.1 = p.1 then lam q.2 ^ j.val else 0 := by
      exact fixed_first_literal_coordinate1616 n e (lam q.2) p.1 q.1 j'
    have hz' : (∑ q : D × Fin t, a q * (if q.1 = p.1 then lam q.2 ^ j.val else 0)) = 0 := by
      change (∑ q : D × Fin t, a q •
        ((fixedFirstLiteralFrame n e (lam q.2) q.1).comp (LinearMap.inl K V (D → K)))) (e.symm w) = _ at hz
      have hv := hz
      simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,he,LinearMap.zero_apply] at hv
      exact hv
    rw [Fintype.sum_prod_type,Finset.sum_eq_single p.1] at hz'
    · simpa only [if_true] using hz'
    · intro g _ hg
      simp [hg]
    · simp
  exact hp p.2

#print axioms fixed_first_literal_restrictions_independent
end RectangularH3.SharedSpine
