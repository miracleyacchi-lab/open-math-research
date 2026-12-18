import ElevenKernelPrescriptionMatch

namespace RectangularH3.ElevenCore

universe uV

theorem eleven_realize_prescribed_product_kernel
    (b : ℕ) (hb : 70 ≤ b)
    {V : Type uV} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Ψ : CommonScalarDomain →ₗ[ℂ] ScalarTarget)
    (r : Fin 47 → Fin 3)
    (x : Fin 47 → Fin 11 → ℂ)
    (y : Fin 47 → Fin 6 → ℂ)
    (hΨ_surj : Function.Surjective Ψ)
    (hΨ_mark : ∀ i : Fin 6, Ψ (commonDiagMark i) = 0)
    (hΨ_nonmark : ∀ k : Fin 47, Ψ (fun p => x k p.1 * y k p.2) = 0)
    (hx_other : ∀ k : Fin 47, ∀ s : Fin 3, s ≠ r k → x k ⟨8 + s.val, by omega⟩ = 0)
    (hx_self : ∀ k : Fin 47, x k ⟨8 + (r k).val, by omega⟩ = 1)
    (hcap : ∀ s : Fin 3, (Finset.univ.filter (fun k : Fin 47 => r k = s)).card ≤ (b - 6) / 4)
    (hΨ_ker_dim : Module.finrank ℂ Ψ.ker = 53)
    (hΨ_li : LinearIndependent ℂ (Sum.elim commonDiagMark (fun k p => x k p.1 * y k p.2)))
    (hΨ_span :
      Submodule.span ℂ
        (Set.range (Sum.elim commonDiagMark (fun k p => x k p.1 * y k p.2))) = Ψ.ker)
    (F : Fin 8 → (Fin (b - 6) → ℂ) →ₗ[ℂ] V)
    (A₀ : (Fin 8 → Fin (b - 6) → ℂ) →ₗ[ℂ] V)
    (hA₀_eq : ∀ z : Fin 8 → Fin (b - 6) → ℂ, A₀ z = ∑ t : Fin 8, F t (z t))
    (hA₀_span :
      Submodule.span ℂ
        {z : Fin 8 → Fin (b - 6) → ℂ |
          z ∈ A₀.ker ∧
          ∃ (x' : Fin 8 → ℂ) (y' : Fin (b - 6) → ℂ), z = fun t j => x' t * y' j} = A₀.ker)
    (a : Fin 4 → Fin 8)
    (c : ℂ) 
    (v : Fin 47 → Fin 4 → (Fin (b - 6) → ℂ))
    (hv : ∀ s : Fin 3, LinearIndependent ℂ
      (fun p : {q : Fin 47 × Fin 4 // r q.1 = s} => v p.val.1 p.val.2))
    (C : (Fin 11 → Fin 6 → ℂ) →ₗ[ℂ] V)
    (hm : ∀ i : Fin 6, C (fun row col =>
      (Pi.single ⟨i.val, by omega⟩ (1 : ℂ) : Fin 11 → ℂ) row *
      (Pi.single i (1 : ℂ) : Fin 6 → ℂ) col) = 0)
    (hp : ∀ k, C (fun row col => x k row * y k col) =
      ∑ i : Fin 4, ((∑ t : Fin 8, x k ⟨t.val, by omega⟩ • F t (v k i)) +
        c • F (a i) (v k i))) :
    ∃ (psi : (Fin 11 → Fin 6 → ℂ) →ₗ[ℂ] ScalarTarget)
      (A : (Fin 11 → Fin (b - 6) → ℂ) →ₗ[ℂ] V),
      (∀ w, psi w = Ψ (fun p => w p.1 p.2)) ∧
      (∀ z, A (fun row => if h : row.val < 8 then z ⟨row.val,h⟩ else 0) = A₀ z) ∧
      Submodule.span ℂ
        {p : (Fin 11 → Fin (b - 6) → ℂ) × (Fin 11 → Fin 6 → ℂ) |
          p ∈ ((A.coprod C).prod (psi.comp (LinearMap.snd ℂ _ _))).ker ∧
          ∃ (u : Fin 11 → ℂ) (w : Fin (b - 6) → ℂ) (q : Fin 6 → ℂ),
            p = (fun i j => u i * w j, fun i j => u i * q j)} =
        ((A.coprod C).prod (psi.comp (LinearMap.snd ℂ _ _))).ker := by
  classical
  obtain ⟨psi, hpsi, _, _, _, _, _, _, _, _, hspan, hbuild⟩ :=
    eleven_combined_product_kernel_of_basis b hb Ψ r x y hΨ_surj hΨ_mark
      hΨ_nonmark hx_other hx_self hcap hΨ_ker_dim hΨ_li hΨ_span F A₀ hA₀_eq hA₀_span a c
  obtain ⟨IS,bS,G,S,A,IC,bC,C₀,hA,_,_,_,_,_,_,_,_,hm₀,hp₀,_,_,_,_,hprod,_⟩ := hbuild v hv
  have he := eleven_combined_kernel_prescription_eq A psi
    (Sum.elim (fun i row col =>
      (Pi.single ⟨i.val, by omega⟩ (1 : ℂ) : Fin 11 → ℂ) row *
      (Pi.single i (1 : ℂ) : Fin 6 → ℂ) col) (fun k row col => x k row * y k col))
    hspan C C₀ (by
      intro j
      cases j with
      | inl i => exact (hm i).trans (hm₀ i).symm
      | inr k => exact (hp k).trans (hp₀ k).symm)
  refine ⟨psi,A,hpsi,?_,?_⟩
  · intro z
    rw [hA]
    simp
  · rw [he]
    exact hprod

end RectangularH3.ElevenCore