import ElevenScalarFixedBasis

namespace RectangularH3.ElevenCore

abbrev SwapIndex := {i // i ∈ leftNodes} × {j // j ∈ rightNodes}

noncomputable def scalarBasisFamily (z : Fin 13 → ℂ) :
    Unit ⊕ SwapIndex → (Fin 9 × Fin 6 → ℂ) :=
  Sum.elim (fun _ => originalScalar z) (fun p => swappedScalar z p.1 p.2)

theorem original_degrees (z : Fin 13 → ℂ) :
    (rootFactor leftNodes z).natDegree < 9 ∧
    (rootFactor rightNodes z).natDegree < 6 := by
  have h := rootFactor_degree_le leftNodes z
  have h' := rootFactor_degree_le rightNodes z
  rw [node_partition.2.2.1] at h
  rw [node_partition.2.2.2] at h'
  omega

theorem original_kernel (z : Fin 13 → ℂ) (hz : Function.Injective z) :
    scalarEvaluation z (originalScalar z) = 0 := by
  apply polynomialProduct_kernel z _ _ (original_degrees z).1 (original_degrees z).2
  intro j
  apply mul_eq_zero.mpr
  rw [rootFactor_zero_iff _ z hz,rootFactor_zero_iff _ z hz]
  have h : j ∈ leftNodes ∪ rightNodes := by rw [node_partition.2.1]; simp
  exact Finset.mem_union.mp h

theorem original_cross_zero (z : Fin 13 → ℂ) (hz : Function.Injective z)
    (p : SwapIndex) :
    crossEvaluation (z p.1.val) (z p.2.val) (originalScalar z) = 0 := by
  rw [originalScalar,polynomialProduct_cross _ _ (original_degrees z).1
    (original_degrees z).2,(rootFactor_zero_iff _ z hz _).mpr p.1.property,zero_mul]

theorem original_nonzero (z : Fin 13 → ℂ) (hz : Function.Injective z) :
    originalScalar z ≠ 0 := by
  intro h
  let i : Fin 13 := 0
  let j : Fin 13 := 8
  have hi : i ∉ rightNodes := by decide
  have hj : j ∉ leftNodes := by decide
  have he := congrArg (crossEvaluation (z j) (z i)) h
  rw [originalScalar,polynomialProduct_cross _ _ (original_degrees z).1
    (original_degrees z).2,map_zero] at he
  exact (mul_ne_zero (fun h => hj ((rootFactor_zero_iff _ z hz _).mp h))
    (fun h => hi ((rootFactor_zero_iff _ z hz _).mp h))) he

theorem scalarBasisFamily_independent (z : Fin 13 → ℂ) (hz : Function.Injective z) :
    LinearIndependent ℂ (scalarBasisFamily z) := by
  apply scalar_swap_independence (originalScalar z)
    (fun p : SwapIndex => swappedScalar z p.1 p.2)
    (fun p => crossEvaluation (z p.1.val) (z p.2.val))
  · exact original_cross_zero z hz
  · intro p
    exact (swappedScalar_cross z hz p.1 p.1 p.2 p.2).mpr ⟨rfl,rfl⟩
  · intro p q hpq
    by_contra hn
    obtain ⟨h1,h2⟩ := (swappedScalar_cross z hz q.1 p.1 q.2 p.2).mp hn
    exact hpq (Prod.ext h1 h2)
  · exact original_nonzero z hz

theorem scalarBasisFamily_span (z : Fin 13 → ℂ) (hz : Function.Injective z) :
    Submodule.span ℂ (Set.range (scalarBasisFamily z)) = (scalarEvaluation z).ker := by
  classical
  have hle : Submodule.span ℂ (Set.range (scalarBasisFamily z)) ≤
      (scalarEvaluation z).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases i with
    | inl u => exact original_kernel z hz
    | inr p => exact swappedScalar_kernel z hz p.1 p.2
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [scalarEvaluation_kernel_dimension z hz,
    finrank_span_eq_card (scalarBasisFamily_independent z hz)]
  have hc : Fintype.card (Unit ⊕ SwapIndex) = 41 := by decide
  omega

#print axioms scalarBasisFamily_span
end RectangularH3.ElevenCore
