import ProjectiveSupportRows131

/-! Dimension of the actual first-order word velocities of the fixed-pair
Gale fibre: precisely ν + h p, rather than a bound for arbitrary unrelated
planes. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K : Type*} [Field K]

private theorem finrank_comap_of_support_le_range131 {X Y : Type*}
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K X]
    (A : X →ₗ[K] Y) (S : Submodule K Y) (hS : S ≤ LinearMap.range A) :
    finrank K (S.comap A) = finrank K (LinearMap.ker A) + finrank K S := by
  have hK : LinearMap.ker A ≤ S.comap A := by
    intro x hx
    change A x ∈ S
    rw [LinearMap.mem_ker.mp hx]
    exact S.zero_mem
  have hR : LinearMap.range (A.domRestrict (S.comap A)) = S := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    · intro hy
      obtain ⟨x,hx⟩ := hS hy
      exact ⟨⟨x,by change A x ∈ S; rwa [hx]⟩,hx⟩
  have h := (A.domRestrict (S.comap A)).finrank_range_add_finrank_ker
  rw [hR,LinearMap.ker_domRestrict,(Submodule.comapSubtypeEquivOfLe hK).finrank_eq] at h
  exact h.symm.trans (add_comm _ _)

variable {H R V : Type*} {C : R → Type*}

/-- The H support rows inside the literal coordinate space of the Gale map. -/
def SupportRowSpace131 (P : Submodule K (V → K)) : Submodule K (H × V → K) where
  carrier := {u | ∀ h, (fun v => u (h,v)) ∈ P}
  zero_mem' := fun _ => P.zero_mem
  add_mem' := fun a b h => P.add_mem (a h) (b h)
  smul_mem' := fun k _ hu h => P.smul_mem k (hu h)

private def supportRowEquiv131 (P : Submodule K (V → K)) :
    SupportRowSpace131 (H:=H) P ≃ₗ[K] (H → P) where
  toFun u h := ⟨fun v => u.1 (h,v), u.2 h⟩
  invFun w := ⟨fun hv => (w hv.1 : V → K) hv.2,fun h => (w h).2⟩
  left_inv u := by rfl
  right_inv w := by rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype H] [Fintype R] [Fintype V] [∀ i, Fintype (C i)]

theorem support_rows_finrank131 (P : Submodule K (V → K)) :
    finrank K (SupportRowSpace131 (H:=H) P) = Fintype.card H * finrank K P := by
  rw [(supportRowEquiv131 (H:=H) P).finrank_eq,Module.finrank_pi_fintype]
  simp

/-- The support row space embeds as a whole in the actual base Gale range.
Each row is independently prescribed, then lifted on that same pair. -/
theorem support_rows_le_base_range131 [Infinite K] (B : (i : R) → C i → V → K)
    (Γ : Matrix H R K) (f : Matrix ((i : R) × C i) Unit K)
    (hΓ : Γ.rank = Fintype.card H)
    (hmax : ∀ Λ : Matrix H R K, Λ.rank = Fintype.card H →
      (fixedPairGale B Λ).rank ≤ (fixedPairGale B Γ).rank)
    (hf : fixedPairGale B Γ * f = 0) :
    SupportRowSpace131 (H:=H) (Support131 B f) ≤
      LinearMap.range (fixedPairGale B Γ).mulVecLin := by
  intro u hu
  let U : Matrix (H × V) Unit K := Matrix.of fun hv _ => u hv
  have hU : ∀ h, (fun v => U (h,v) ()) ∈ Support131 B f := hu
  obtain ⟨Δ,hΔ⟩ := (row_support_iff131 B f U).mpr hU
  obtain ⟨g,hg⟩ := coefficient_velocity_lift131 B Γ Δ f hΓ
    (fun t ht => hmax (Γ+t • Δ) ht) hf
  have hm : fixedPairGale B Γ * (-g) = U := by
    rw [Matrix.mul_neg]
    exact (eq_neg_iff_add_eq_zero.mpr (hΔ ▸ hg)).symm
  refine ⟨(-g).col (),?_⟩
  exact congrArg (fun M : Matrix (H × V) Unit K => M.col ()) hm

/-- The space of all admissible fixed-pair word velocities has dimension
ν + hp. The support characterization and actual arcs are in the preceding
module (word_velocity_iff131 and support_word_third_arc131). -/
theorem actual_word_velocity_finrank131 [Infinite K] (B : (i : R) → C i → V → K)
    (Γ : Matrix H R K) (f : Matrix ((i : R) × C i) Unit K)
    (hΓ : Γ.rank = Fintype.card H)
    (hmax : ∀ Λ : Matrix H R K, Λ.rank = Fintype.card H →
      (fixedPairGale B Λ).rank ≤ (fixedPairGale B Γ).rank)
    (hf : fixedPairGale B Γ * f = 0) :
    finrank K ((SupportRowSpace131 (H:=H) (Support131 B f)).comap
      (fixedPairGale B Γ).mulVecLin) =
      finrank K (LinearMap.ker (fixedPairGale B Γ).mulVecLin) +
        Fintype.card H * finrank K (Support131 B f) := by
  rw [finrank_comap_of_support_le_range131 _ _ (support_rows_le_base_range131 B Γ f hΓ hmax hf),
    support_rows_finrank131]

#print axioms support_rows_finrank131
#print axioms support_rows_le_base_range131
#print axioms actual_word_velocity_finrank131
end
end RectangularH3.Projective
