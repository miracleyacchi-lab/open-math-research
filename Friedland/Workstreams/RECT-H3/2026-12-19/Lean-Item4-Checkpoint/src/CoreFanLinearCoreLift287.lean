import SmallWideCoreGraphSurj154

/-! Choose linear marked-factor velocities for every actual quotient
velocity. This identifies the core part of a common chart tangent
without choosing unrelated arcs separately for each direction. -/
namespace RectangularH3.FortyEight.SmallWide
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p : ℕ}

abbrev FanCoreUVW287 (n q R : G → ℕ) (p : ℕ) :=
  (Label149 R → Fin p → ℂ) × (Label149 R → Col149 n → ℂ) × CoreArray154 n q p

def fanCoreVelocityRelation287 (D : Blocks149 n q R p) :
    Submodule ℂ (FanCoreUVW287 n q R p) where
  carrier := {t | coreVelocity152 D t.1 t.2.1 t.2.2}
  zero_mem' := by
    intro l d
    simp
  add_mem' := by
    rintro ⟨u₁,v₁,Q₁⟩ ⟨u₂,v₂,Q₂⟩ h₁ h₂ l d
    change coreVelocity152 D u₁ v₁ Q₁ at h₁
    change coreVelocity152 D u₂ v₂ Q₂ at h₂
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_mul,
      Finset.sum_add_distrib]
    rw [h₁ l d,h₂ l d]
    abel
  smul_mem' := by
    rintro z ⟨u,v,Q⟩ h l d
    change coreVelocity152 D u v Q at h
    change _ = -((∑ i, (z • u) l i * (∑ j, D.globalY l j * D.globalF i j d)) +
      (∑ j, (z • v) l j * (∑ i, D.x l i * D.globalF i j d)))
    change (∑ i, ∑ j, literalRadial149 D l i j * (z • Q) i j d) = _
    simp only [Pi.smul_apply, smul_eq_mul]
    simp_rw [show ∀ (x y : ℂ), x * (z * y) = z * (x*y) from by intro x y; ring,
      mul_assoc, ← Finset.mul_sum, h l d]
    ring

def fanCoreVelocityProjection287 (D : Blocks149 n q R p) :
    fanCoreVelocityRelation287 D →ₗ[ℂ] coreVelocities154 D where
  toFun a := ⟨a.val.2.2, a.val.1, a.val.2.1, a.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fan_core_linear_lift287 (D : Blocks149 n q R p) :
    ∃ U : coreVelocities154 D →ₗ[ℂ] (Label149 R → Fin p → ℂ),
      ∃ V : coreVelocities154 D →ₗ[ℂ] (Label149 R → Col149 n → ℂ),
        ∀ Q, coreVelocity152 D (U Q) (V Q) Q.val := by
  have h : Function.Surjective (fanCoreVelocityProjection287 D) := by
    intro Q
    obtain ⟨u,v,hQ⟩ := Q.property
    exact ⟨⟨⟨u,v,Q.val⟩,hQ⟩,Subtype.ext rfl⟩
  obtain ⟨L,hL⟩ := (fanCoreVelocityProjection287 D).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  let A := (fanCoreVelocityRelation287 D).subtype.comp L
  refine ⟨(LinearMap.fst ℂ _ _).comp A,
    (LinearMap.fst ℂ _ _).comp ((LinearMap.snd ℂ _ _).comp A), fun Q => ?_⟩
  have eq : (L Q).val.2.2 = Q.val := congrArg Subtype.val ((LinearMap.congr_fun hL) Q)
  exact eq ▸ (L Q).property

#print axioms fan_core_linear_lift287
end
end RectangularH3.FortyEight.SmallWide
