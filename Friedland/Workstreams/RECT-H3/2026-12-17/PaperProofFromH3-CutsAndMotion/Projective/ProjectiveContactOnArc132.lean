import ProjectiveActualContact132

/-! The physical fixed-pair kernel arc and its actual projected contact
flag are jointly realized on the original common open. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K : Type*} [Field K]
variable {H R V W : Type*} {C : R → Type*}
  [Fintype H] [Fintype R] [Fintype V] [∀ i, Fintype (C i)]
  [AddCommGroup W] [Module K W] {T : R → Type*}
  [∀ i, AddCommGroup (T i)] [∀ i, Module K (T i)]

theorem genuine_contact_arc132
    (B : (i : R) → C i → V → K) (Γ : Matrix H R K)
    (f g : Matrix ((i : R) × C i) Unit K)
    (e : (V → K) →ₗ[K] Module.Dual K W) (X : ∀ i, T i →ₗ[K] W)
    (hess : ∀ i, Module.Dual K W →ₗ[K] (T i →ₗ[K] Module.Dual K (T i)))
    (hΓ : Γ.rank = Fintype.card H)
    (hmax : ∀ Λ : Matrix H R K, Λ.rank = Fintype.card H →
      (fixedPairGale B Λ).rank ≤ (fixedPairGale B Γ).rank)
    (hf : fixedPairGale B Γ * f = 0)
    (hg : ∀ h, (fun v => (fixedPairGale B Γ * g) (h,v) ()) ∈ Support131 B f) :
    ∃ (Δ : Matrix H R K) (N : Matrix ((i : R) × C i) Unit K[X]) (d q : K[X]),
      d.eval 0 = 1 ∧ q.eval 0 ≠ 0 ∧ pCoeff 0 N = f ∧
      pCoeff 1 N = d.coeff 1 • f + g ∧
      ∀ t, q.eval t ≠ 0 → let ft := (d.eval t)⁻¹ • atParam N t
        d.eval t ≠ 0 ∧ (Γ+t • Δ).rank = Fintype.card H ∧
        fixedPairGale B (Γ+t • Δ) * ft = 0 ∧
        (Support131 B ft).map e ≤
          (⨆ i, contactImage132 (wordTests132 B ft e (X i))
            (hess i (e ((pairValues B ft).col i))) (X i)).dualAnnihilator := by
  obtain ⟨Δ,hΔ⟩ := (word_velocity_iff131 B Γ f g).mpr hg
  obtain ⟨N,d,q,hd,hq,hN0,hN1,hArc⟩ := actual_fixed_pair_gale_arc B Γ Δ f g hΓ
    (fun t ht => hmax (Γ+t • Δ) ht) hf hΔ
  refine ⟨Δ,N,d,q,hd,hq,hN0,hN1,fun t ht => ?_⟩
  obtain ⟨hd',hg',hker⟩ := hArc t ht
  exact ⟨hd',hg',hker,actual_arc_le_joint_contact_flag132 B N d e X hess t⟩

/-- Exact remaining dimension of the coflag once the physical intersection
dimension is known. This does not prove that geometric intersection. -/
theorem contact_coflag_dimension132 [FiniteDimensional K W]
    (S A : Submodule K W) (w : ℕ)
    (h : w + finrank K ↥(S ⊓ A) = finrank K A) :
    finrank K ↥(S.dualAnnihilator ⊓ A.dualAnnihilator) + w =
      finrank K S.dualAnnihilator := by
  have hS := Subspace.finrank_add_finrank_dualAnnihilator_eq S
  have hSup := Subspace.finrank_add_finrank_dualAnnihilator_eq (S ⊔ A)
  have hSA := Submodule.finrank_sup_add_finrank_inf_eq S A
  rw [Submodule.dualAnnihilator_sup_eq] at hSup
  omega

#print axioms genuine_contact_arc132
#print axioms contact_coflag_dimension132
end
end RectangularH3.Projective
