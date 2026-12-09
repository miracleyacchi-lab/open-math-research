import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R2

/- Uncompiled draft for the exact official step, not a disproof of its parent.
   Source: upstream 9f2024ae6b2bc0e4772a124be30495b18c5517b8,
   R2.lean blob dbcbdf9a1950e5122cda7de103a4ec3f8026c8ea.
   Only the new-B / old-C strip is used. -/

namespace ResearchVerification.Friedland.RectangularBorder

open scoped BigOperators

abbrev Input := (Fin 3 × Fin 3) ⊕ ((Fin 3 × Fin 2) ⊕
  ((Fin 3 × Fin 330) ⊕ (Fin 487 × Fin 2)))
abbrev Output := Fin 3 × Fin 2 × Fin 330

noncomputable def stripMap
    (X : Fin 3 → Fin 3 → ℂ) (Y : Fin 3 → Fin 2 → ℂ)
    (Z : Fin 3 → Fin 330 → ℂ) (x : Fin 487 → Fin 3 → ℂ)
    (z : Fin 487 → Fin 330 → ℂ) : (Input → ℂ) →ₗ[ℂ] (Output → ℂ) :=
  LinearMap.pi fun q : Output =>
    (∑ t : Fin 3,
      (Y t q.2.1 * Z t q.2.2) • LinearMap.proj (Sum.inl (t,q.1)) +
      (X t q.1 * Z t q.2.2) • LinearMap.proj (Sum.inr (Sum.inl (t,q.2.1))) +
      (X t q.1 * Y t q.2.1) • LinearMap.proj (Sum.inr (Sum.inr (Sum.inl (t,q.2.2))))) +
    ∑ t : Fin 487,
      (x t q.1 * z t q.2.2) • LinearMap.proj (Sum.inr (Sum.inr (Sum.inr (t,q.2.1))))

theorem not_surjective_strip
    (L : (Input → ℂ) →ₗ[ℂ] (Output → ℂ)) : ¬ Function.Surjective L := by
  intro hs
  have h := LinearMap.finrank_le_finrank_of_surjective hs
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at h
  have hi : Fintype.card Input = 1979 := by
    simp [Input, Fintype.card_sum, Fintype.card_prod]
  have ho : Fintype.card Output = 1980 := by
    simp [Output, Fintype.card_prod]
  omega

theorem exact_R2_H3_false : ¬ OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R2.H3 := by
  intro h
  unfold OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R2.H3 at h
  have hE : ∀ p : ℕ, (3,320,330) ≠ (3,2*p+1,2*p+1) := by
    intro p hp
    have h1 := congrArg (fun q : ℕ × ℕ × ℕ => q.2.1) hp
    have h2 := congrArg (fun q : ℕ × ℕ × ℕ => q.2.2) hp
    simp only at h1 h2
    omega
  obtain ⟨X,Y,Z,x,y,z,hspan⟩ := h 3 10 320 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by simpa using hE)
  let XX : Fin 3 → Fin 3 → ℂ := fun t i => (X t i).val
  let YY : Fin 3 → Fin 2 → ℂ := fun t j => (Y t (.inl j)).val
  let ZZ : Fin 3 → Fin 330 → ℂ := fun t k => (Z t (.inr k)).val
  let xx : Fin 487 → Fin 3 → ℂ := fun t i => (x t i).val
  let zz : Fin 487 → Fin 330 → ℂ := fun t k => (z t k).val
  let L := stripMap XX YY ZZ xx zz
  apply not_surjective_strip L
  intro f
  let T : Fin 3 → (Fin 2 ⊕ Fin 320) → (Fin 2 ⊕ Fin 330) → ℂ :=
    fun i j k => match j, k with
      | .inl j, .inr k => f (i,j,k)
      | _, _ => 0
  obtain ⟨U,V,W,v,w,heq⟩ := hspan T
  let g : Input → ℂ := fun q => match q with
    | .inl (t,i) => U t i
    | .inr (.inl (t,j)) => V t (.inl j)
    | .inr (.inr (.inl (t,k))) => W t (.inr k)
    | .inr (.inr (.inr (t,j))) => v t j
  refine ⟨g, ?_⟩
  funext q
  rcases q with ⟨i,j,k⟩
  have hh := heq i (Sum.inl j) (Sum.inr k) (Or.inl rfl)
  simpa [L, stripMap, XX, YY, ZZ, xx, zz, g, T, smul_eq_mul,
    mul_comm, mul_left_comm, mul_assoc] using hh.symm

#print axioms exact_R2_H3_false

end ResearchVerification.Friedland.RectangularBorder
