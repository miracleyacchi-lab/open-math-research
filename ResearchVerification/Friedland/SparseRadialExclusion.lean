import ResearchVerification.Friedland.ScalarSupportDetector

/-! One common collection of actual long-factor pairs detects every
scalar array of support cardinality at most the number of pairs.
This packages the existing finite-support polynomial argument into
the form needed for first-conciseness in square H2. -/

namespace ResearchVerification.Friedland.SparseRadialExclusion

open scoped BigOperators

/-- Every support in the finite family is tested with the same pairs.
The support and the scalar array may be chosen afterwards. -/
theorem simultaneous_sparse {J C R : Type}
    [Fintype J] [Fintype C] [Fintype R] :
    ∃ Y : R → J → ℂ, ∃ Z : R → C → ℂ,
      ∀ (S : Finset (J × C)) (f : J × C → ℂ),
        S.card ≤ Fintype.card R →
        (∀ p,p ∉ S → f p=0) →
        (∀ r,(∑ p : J × C,f p*Y r p.1*Z r p.2)=0) → f=0 := by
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
  obtain ⟨Y,Z,hdet⟩ := ScalarSupportDetector.simultaneous (R:=R) U e hcard
  refine ⟨Y,Z,?_⟩
  intro S f hS hsupport hrad
  let k : K := ⟨S,hS⟩
  have hres (r : R) : (∑ q : U k,f q.val*Y r q.val.1*Z r q.val.2)=0 := by
    let g (p : J × C) := f p*Y r p.1*Z r p.2
    have H := Fintype.sum_subtype_add_sum_subtype (fun p : J × C => p ∈ S) g
    have hz : (∑ q : {p : J × C // p ∉ S},g q.val)=0 := by
      apply Finset.sum_eq_zero
      intro q _
      simp [g,hsupport q.val q.property]
    rw [hz,add_zero] at H
    exact H.trans (hrad r)
  have H := hdet k (fun q => f q.val) hres
  funext p
  by_cases hp : p ∈ S
  · exact congrFun H (⟨p,hp⟩ : U k)
  · exact hsupport p hp

#print axioms simultaneous_sparse

end ResearchVerification.Friedland.SparseRadialExclusion
