import ResearchVerification.Friedland.ScalarRadialIncidence

/-! Finite rational matrix families can be polynomialized by one
common denominator. Scaling by a nonzero scalar preserves exactly the
radial equations, so the scalar incidence theorem applies to genuine
rational Schur charts without treating their entries as independent. -/

namespace ResearchVerification.Friedland.RationalRadialIncidence

open MvPolynomial RationalIncidence ScalarRadialIncidence
open scoped BigOperators

/-- One common power of the actual denominator clears every entry. -/
theorem clear_denominators {P Q : Type} [Fintype Q] (D : MvPolynomial P ℂ)
    (F : Q → Localization.Away D) :
    ∃ (N : ℕ) (M : Q → MvPolynomial P ℂ),
      ∀ q,algebraMap (MvPolynomial P ℂ) (Localization.Away D) (M q)=
        F q*(algebraMap (MvPolynomial P ℂ) (Localization.Away D) D)^N := by
  classical
  choose n a ha using fun q => IsLocalization.Away.surj D (F q)
  let N := Finset.univ.sup n
  refine ⟨N,fun q => a q*D^(N-n q),?_⟩
  intro q
  have hn : n q ≤ N := Finset.le_sup (Finset.mem_univ q)
  rw [map_mul,map_pow,← ha q,mul_assoc,← pow_add,show n q+(N-n q)=N by omega]

/-- The actual rational incidence bad set is cut out by a nonzero
polynomial on the tuple of independent long-factor pairs. -/
theorem rational_radial_relation {P J C R : Type} [Fintype P] [Fintype J]
    [Fintype C] [Fintype R] (D : MvPolynomial P ℂ)
    (F : J → C → Localization.Away D)
    (hJ : Nonempty J) (hd : Fintype.card P<Fintype.card R) :
    ∃ Q : MvPolynomial (R × (J ⊕ C)) ℂ,Q ≠ 0 ∧
      ∀ (x : P → ℂ) (hx : eval x D ≠ 0) (v : R × (J ⊕ C) → ℂ),
        (∃ i j,specialize D x hx (F i j) ≠ 0) →
        (∀ r,(∑ i,∑ j,specialize D x hx (F i j)*
          v (r,.inl i)*v (r,.inr j))=0) →
        eval v Q=0 := by
  classical
  obtain ⟨N,M,hM⟩ := clear_denominators D (fun q : J × C => F q.1 q.2)
  obtain ⟨Q,hQ,hzero⟩ := radial_relation (R:=R) (fun i j => M (i,j)) hJ hd
  refine ⟨Q,hQ,?_⟩
  intro x hx v hnon hbad
  have hspec (i : J) (j : C) :
      eval x (M (i,j))=specialize D x hx (F i j)*(eval x D)^N := by
    have H := congrArg (specialize D x hx) (hM (i,j))
    simpa only [specialize_poly,map_mul,map_pow] using H
  have hnon' : ∃ i j,eval x (M (i,j)) ≠ 0 := by
    obtain ⟨i,j,hij⟩ := hnon
    exact ⟨i,j,by rw [hspec]; exact mul_ne_zero hij (pow_ne_zero N hx)⟩
  have hbad' (r : R) :
      (∑ i,∑ j,eval x (M (i,j))*v (r,.inl i)*v (r,.inr j))=0 := by
    simp_rw [hspec]
    have H : (∑ i,∑ j,specialize D x hx (F i j)*(eval x D)^N*
        v (r,.inl i)*v (r,.inr j))=
        (∑ i,∑ j,specialize D x hx (F i j)*
          v (r,.inl i)*v (r,.inr j))*(eval x D)^N := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [H,hbad,zero_mul]
  exact hzero x v hnon' hbad'

#print axioms clear_denominators
#print axioms rational_radial_relation

end ResearchVerification.Friedland.RationalRadialIncidence
