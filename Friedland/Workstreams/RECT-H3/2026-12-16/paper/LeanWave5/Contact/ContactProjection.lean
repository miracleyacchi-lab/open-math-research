import ContactFresh

namespace RectangularH3.Contact
variable {K A B V : Type*} [Field K] [Fintype A] [Fintype B]
  [AddCommGroup V] [Module K V]

/-- CROSS_COST §3: one independently general product makes projection
injective on every member of a finite simultaneous family. The product
is from literal Segre coordinates, not a freely chosen vector of V. -/
theorem generic_projection_preserves {I : Type*} [Fintype I]
    (Q : (A × B → K) →ₗ[K] V) (hQ : Function.Surjective Q)
    (U : I → Submodule K V) (hU : ∀ i, U i ≠ ⊤) :
    Generic (fun z => ∀ i, Function.Injective
      (((K ∙ Q (freshProduct z)).mkQ).comp (U i).subtype)) := by
  apply (generic_fresh_avoid Q hQ U hU).mono
  intro z h i x y hxy
  apply Subtype.ext
  have hk : (x.val - y.val) ∈ K ∙ Q (freshProduct z) := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (K ∙ Q (freshProduct z)).mkQ (x.val - y.val) = 0
    rw [map_sub,sub_eq_zero]
    exact hxy
  have hm : (x.val - y.val) ∈ U i := (U i).sub_mem x.property y.property
  have hh := Submodule.disjoint_def.mp (Submodule.disjoint_span_singleton_of_notMem (h i))
  exact sub_eq_zero.mp (hh _ hm hk)

#print axioms generic_projection_preserves
end RectangularH3.Contact
