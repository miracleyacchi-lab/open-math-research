import ResearchVerification.Friedland.ScalarSupportDetector

/-! One common collection of actual long-factor pairs detects every
scalar array of support cardinality at most the number of pairs.
This packages the existing finite-support polynomial argument into
the form needed for first-conciseness in square H2. -/

namespace ResearchVerification.Friedland.SparseRadialExclusion

open MvPolynomial
open scoped BigOperators

/-- Every support in the finite family is tested with the same pairs.
The support and the scalar array may be chosen afterwards. -/
theorem simultaneous_sparse_open {J C R : Type}
    [Fintype J] [Fintype C] [Fintype R] :
    ∃ Q : MvPolynomial (R × (J ⊕ C)) ℂ,Q ≠ 0 ∧
      ∀ v : R × (J ⊕ C) → ℂ,eval v Q ≠ 0 →
        ∀ (S : Finset (J × C)) (f : J × C → ℂ),
          S.card ≤ Fintype.card R →
          (∀ p,p ∉ S → f p=0) →
          (∀ r,(∑ p : J × C,f p*v (r,.inl p.1)*v (r,.inr p.2))=0) → f=0 := by
  classical
  let K := {S : Finset (J × C) // S.card ≤ Fintype.card R}
  let : Fintype K := Fintype.ofFinite _
  let U (k : K) := {p : J × C // p ∈ k.val}
  let : ∀ k : K,Fintype (U k) := fun k =>
    inferInstanceAs (Fintype {p : J × C // p ∈ k.val})
  let e (k : K) : U k ↪ J × C := ⟨Subtype.val,Subtype.val_injective⟩
  have hcard (k : K) : Fintype.card (U k) ≤ Fintype.card R := by
    change Fintype.card {p : J × C // p ∈ k.val} ≤ Fintype.card R
    rw [Fintype.card_coe]
    exact k.property
  choose x hx using fun k : K => ScalarSupportDetector.local_specialization
    (R:=R) (e k) (hcard k)
  choose Q hQ hgood using fun k : K => CommonBorderGlue.surjectivity_polynomial
    (ScalarSupportDetector.matrix (R:=R) (e k)) (x k) (hx k)
  refine ⟨∏ k,Q k,Finset.prod_ne_zero_iff.mpr (fun k _ => hQ k),?_⟩
  intro v hv S f hS hsupport hrad
  let Y (r : R) (i : J) := v (r,.inl i)
  let Z (r : R) (j : C) := v (r,.inr j)
  have hprod : (∏ k,eval v (Q k)) ≠ 0 := by simpa only [map_prod] using hv
  let k : K := ⟨S,hS⟩
  have hres (r : R) : (∑ q : U k,f q.val*Y r q.val.1*Z r q.val.2)=0 := by
    let g (p : J × C) := f p*Y r p.1*Z r p.2
    have he : (∑ q : U k,g q.val)=∑ p ∈ S,g p := by
      refine Finset.sum_bij (fun q _ => q.val) ?_ ?_ ?_ ?_
      · intro q _
        exact q.property
      · intro q _ q' _ h
        exact Subtype.ext h
      · intro p hp
        exact ⟨⟨p,hp⟩,Finset.mem_univ _,rfl⟩
      · intro q _
        rfl
    have hsum : (∑ p ∈ S,g p)=∑ p,g p := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro p _ hp
      simp [g,hsupport p hp]
    change (∑ q : U k,g q.val)=0
    exact he.trans (hsum.trans (hrad r))
  have H := ScalarSupportDetector.zero_of_surjective (e k) v
    (hgood k v (Finset.prod_ne_zero_iff.mp hprod k (Finset.mem_univ k)))
    (fun q => f q.val) hres
  funext p
  by_cases hp : p ∈ S
  · exact congrFun H (⟨p,hp⟩ : U k)
  · exact hsupport p hp

/-- Existence form of the common nonzero polynomial. -/
theorem simultaneous_sparse {J C R : Type}
    [Fintype J] [Fintype C] [Fintype R] :
    ∃ Y : R → J → ℂ, ∃ Z : R → C → ℂ,
      ∀ (S : Finset (J × C)) (f : J × C → ℂ),
        S.card ≤ Fintype.card R →
        (∀ p,p ∉ S → f p=0) →
        (∀ r,(∑ p : J × C,f p*Y r p.1*Z r p.2)=0) → f=0 := by
  obtain ⟨Q,hQ,hgood⟩ := simultaneous_sparse_open (J:=J) (C:=C) (R:=R)
  have hex : ∃ v : R × (J ⊕ C) → ℂ,eval v Q ≠ 0 := by
    by_contra! H
    apply hQ
    apply MvPolynomial.funext
    intro v
    rw [H v,map_zero]
  obtain ⟨v,hv⟩ := hex
  exact ⟨fun r i => v (r,.inl i),fun r j => v (r,.inr j),hgood v hv⟩

#print axioms simultaneous_sparse_open
#print axioms simultaneous_sparse

end ResearchVerification.Friedland.SparseRadialExclusion
