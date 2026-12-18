import ElevenPolynomialWitnesses

namespace RectangularH3.ElevenCore

/-- The two families of determinant conditions share one coordinate
assignment, even when their matrix sizes differ. -/
theorem joint_block_witness
    {I : Type*} [Fintype I]
    (ordered : I → I → MvPolynomial (ProductVariable I) ℂ)
    (radial : I → Fin 6 → MvPolynomial (ProductVariable I) ℂ)
    (ho : ∀ s t, ordered s t ≠ 0)
    (hr : ∀ s i, radial s i ≠ 0) :
    ∃ x : ProductVariable I → ℂ,
      (∀ s t, MvPolynomial.eval x (ordered s t) ≠ 0) ∧
      (∀ s i, MvPolynomial.eval x (radial s i) ≠ 0) := by
  classical
  let f : (I × I) ⊕ (I × Fin 6) → MvPolynomial (ProductVariable I) ℂ :=
    Sum.elim (fun p => ordered p.1 p.2) (fun p => radial p.1 p.2)
  let l := (Finset.univ.toList : List ((I × I) ⊕ (I × Fin 6))).map f
  have hl : ∀ q ∈ l, q ≠ 0 := by
    intro q hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    cases j with
    | inl p => exact ho p.1 p.2
    | inr p => exact hr p.1 p.2
  obtain ⟨x,hx⟩ := common_polynomial_point l hl
  refine ⟨x, ?_, ?_⟩
  · intro s t
    exact hx (ordered s t) (List.mem_map.mpr ⟨Sum.inl (s,t), by simp, rfl⟩)
  · intro s i
    exact hx (radial s i) (List.mem_map.mpr ⟨Sum.inr (s,i), by simp, rfl⟩)

#print axioms joint_block_witness

end RectangularH3.ElevenCore
