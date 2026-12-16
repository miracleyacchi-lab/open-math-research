import ContactMotion

namespace RectangularH3.Contact
open Module
variable {K V P A B : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup P] [Module K P] [FiniteDimensional K P]
  [Fintype A] [Fintype B] [Infinite K]

/-- The CROSS_COST projected-record geometry and its first-order lower
bound hold on one and the same chosen fresh-product quotient. -/
theorem projected_record_fixed_motion {I J : Type*} [Fintype I] [Fintype J]
    (Q : (A × B → K) →ₗ[K] V) (hQ : Function.Surjective Q)
    (S : Submodule K V) (T : I → Submodule K V)
    (F : J → Submodule K (Module.Dual K V)) (n : ℕ)
    (hd : ∀ i, finrank K ↥(S ⊔ T i) + n ≤ finrank K V) (hn : n ≤ finrank K V)
    (hc : Finset.univ.sup (fun i => S ⊓ T i) = S)
    (D : P →ₗ[K] (V →ₗ[K] V))
    (hSec : ∀ p i x, x ∈ S ⊓ T i → ∃ y ∈ T i, y - D p x ∈ S)
    (C : ℕ) (hC : C ≤ finrank K (LinearMap.range (graphDerivative S D))) :
    ∃ s : List (A ⊕ B → K), s.length = n ∧
      let l := s.map (Q ∘ freshProduct)
      let B₀ := prefixSpan (K := K) l
      let π := B₀.mkQ
      finrank K B₀ = n ∧
      (∀ i, Function.Injective (π.comp (S ⊔ T i).subtype)) ∧
      Finset.univ.sup (fun i => (S.map π).comap π ⊓ T i) = S ∧
      (∀ j, finrank K (cutList (F j) l) = finrank K (F j) - n) ∧
      C ≤ finrank K (LinearMap.range (projectedGraphDerivative π S D)) := by
  obtain ⟨s,hs,hdim,hi,hr,hf⟩ := crossCost_fixed_projection Q hQ S T F n hd hn hc
  let B₀ := prefixSpan (K := K) (s.map (Q ∘ freshProduct))
  have he := projectedGraph_rank_eq B₀.mkQ S T D hc hi hSec
  refine ⟨s,hs,hdim,hi,hr,hf,?_⟩
  change C ≤ finrank K (LinearMap.range (projectedGraphDerivative B₀.mkQ S D))
  rwa [← he]

#print axioms projected_record_fixed_motion
end RectangularH3.Contact
