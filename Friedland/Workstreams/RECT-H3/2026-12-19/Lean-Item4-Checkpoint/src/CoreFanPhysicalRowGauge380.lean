import CoreFanPhysicalRecord323

/-! The allowed private changes give one automorphism of the literal
record. They are not global new second-factor marks. Every selected
column and own radial cell is fixed; each pair domain is preserved. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
noncomputable section

variable {U B I : Type*} [DecidableEq U] [DecidableEq B] [DecidableEq I]

def physicalExtendSecond380 (A : (B → ℂ) ≃ₗ[ℂ] (B → ℂ)) :
    (B ⊕ I → ℂ) ≃ₗ[ℂ] (B ⊕ I → ℂ) where
  toFun z := Sum.elim (A (z ∘ Sum.inl)) (z ∘ Sum.inr)
  invFun z := Sum.elim (A.symm (z ∘ Sum.inl)) (z ∘ Sum.inr)
  left_inv := by
    intro z
    funext j
    cases j with
    | inl j => exact congrFun (A.symm_apply_apply (z ∘ Sum.inl)) j
    | inr j => rfl
  right_inv := by
    intro z
    funext j
    cases j with
    | inl j => exact congrFun (A.apply_symm_apply (z ∘ Sum.inl)) j
    | inr j => rfl
  map_add' := by
    intro z w
    funext j
    cases j with
    | inl j =>
      change A ((z ∘ Sum.inl) + (w ∘ Sum.inl)) j = _
      rw [map_add]
      rfl
    | inr j => rfl
  map_smul' := by
    intro a z
    funext j
    cases j with
    | inl j =>
      change A (a • (z ∘ Sum.inl)) j = _
      rw [map_smul]
      rfl
    | inr j => rfl

def physicalRowGauge380 (A : U → (B → ℂ) ≃ₗ[ℂ] (B → ℂ)) :
    (U → B ⊕ I → ℂ) ≃ₗ[ℂ] (U → B ⊕ I → ℂ) :=
  LinearEquiv.piCongrRight (fun u => physicalExtendSecond380 (A u))

omit [DecidableEq U] [DecidableEq B] [DecidableEq I] in
theorem physical_row_gauge_preserves_record380
    (A : U → (B → ℂ) ≃ₗ[ℂ] (B → ℂ)) (p : I ↪ U) :
    (physicalCellRecord323 p (Function.Embedding.inr : I ↪ B ⊕ I)).map
      (physicalRowGauge380 A).toLinearMap =
      physicalCellRecord323 p (Function.Embedding.inr : I ↪ B ⊕ I) := by
  let D := physicalCellRecord323 p (Function.Embedding.inr : I ↪ B ⊕ I)
  let E : (U → B ⊕ I → ℂ) ≃ₗ[ℂ] (U → B ⊕ I → ℂ) := physicalRowGauge380 A
  have hE : ∀ (z : U → B ⊕ I → ℂ), z ∈ D → E z ∈ D := by
    intro z hz
    constructor
    · intro u v hu hv
      cases v with
      | inl j =>
        have hz' : z u ∘ Sum.inl = 0 := by
          funext j
          apply hz.1 u (.inl j) hu
          rintro ⟨i,hi⟩
          change Sum.inr i = Sum.inl j at hi
          cases hi
        change A u (z u ∘ Sum.inl) j = 0
        rw [hz',map_zero]
        rfl
      | inr j =>
        exact (hv ⟨j,rfl⟩).elim
    · intro i
      exact hz.2 i
  have hS : E.symm = physicalRowGauge380 (fun u => (A u).symm) := rfl
  apply le_antisymm
  · rintro y ⟨x,hx,rfl⟩
    exact hE x hx
  · intro y hy
    refine ⟨E.symm y, ?_,E.apply_symm_apply y⟩
    rw [hS]
    constructor
    · intro u v hu hv
      cases v with
      | inl j =>
        have hz' : y u ∘ Sum.inl = 0 := by
          funext j
          apply hy.1 u (.inl j) hu
          rintro ⟨i,hi⟩
          change Sum.inr i = Sum.inl j at hi
          cases hi
        change (A u).symm (y u ∘ Sum.inl) j = 0
        rw [hz',map_zero]
        rfl
      | inr j =>
        exact (hv ⟨j,rfl⟩).elim
    · intro i
      exact hy.2 i

theorem physical_row_gauge_cross380
    (A : U → (B → ℂ) ≃ₗ[ℂ] (B → ℂ)) (p : U) (i : I)
    (x : U → ℂ) (y : B ⊕ I → ℂ) :
    physicalRowGauge380 A (literalCrossMap320 p (.inr i) (x,y)) =
      literalCrossMap320 p (.inr i) (x,physicalExtendSecond380 (A p) y) := by
  funext u v
  cases v with
  | inl j =>
    by_cases hu : u = p
    · subst u
      have h :
          literalCrossMap320 p (.inr i) (x,y) p ∘ Sum.inl = y ∘ Sum.inl := by
        funext v
        simp [literalCrossMap320]
      change A p _ j = _
      rw [h]
      simp [literalCrossMap320,physicalExtendSecond380]
    · have h :
          literalCrossMap320 p (.inr i) (x,y) u ∘ Sum.inl = 0 := by
        funext v
        simp [literalCrossMap320,Ne.symm hu]
      change A u _ j = _
      rw [h,map_zero]
      simp [literalCrossMap320,Ne.symm hu]
  | inr j =>
    change literalCrossMap320 p (.inr i) (x,y) u (.inr j) = _
    rfl

/-- Exact incidence invariance under the change of private input bases:
one inverse transport of the prequotient columns and no motion of the
target flag at all. -/
theorem physical_row_gauge_incidence380 {W N : Type*}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup N] [Module ℂ N]
    (A : U → (B → ℂ) ≃ₗ[ℂ] (B → ℂ))
    (F : (U → B ⊕ I → ℂ) →ₗ[ℂ] W) (flag : W →ₗ[ℂ] N)
    (p : U) (i : I) (x : U → ℂ) (y : B ⊕ I → ℂ) :
    flag ((F.comp (physicalRowGauge380 A).toLinearMap)
      (literalCrossMap320 p (.inr i) (x,(physicalExtendSecond380 (A p)).symm y))) =
      flag (F (literalCrossMap320 p (.inr i) (x,y))) := by
  change flag (F (physicalRowGauge380 A _)) = _
  rw [physical_row_gauge_cross380,LinearEquiv.apply_symm_apply]

/-- The same rowwise action preserves every physical pair domain. -/
theorem physical_row_gauge_preserves_pair380
    (A : U → (B → ℂ) ≃ₗ[ℂ] (B → ℂ)) (p : U) (i : I) :
    (range (literalCrossMap320 p (.inr i : B ⊕ I))).map
      (physicalRowGauge380 A).toLinearMap = range (literalCrossMap320 p (.inr i)) := by
  apply le_antisymm
  · rintro _ ⟨_,⟨⟨x,y⟩,rfl⟩,rfl⟩
    exact ⟨(x,physicalExtendSecond380 (A p) y),(physical_row_gauge_cross380 A p i x y).symm⟩
  · rintro _ ⟨⟨x,y⟩,rfl⟩
    let y' := (physicalExtendSecond380 (A p) (I:=I)).symm y
    refine ⟨_,⟨(x,y'),rfl⟩,?_⟩
    change physicalRowGauge380 A (literalCrossMap320 p (.inr i) (x,y')) = _
    rw [physical_row_gauge_cross380]
    exact congrArg (fun u => literalCrossMap320 p (.inr i) (x,u))
      ((physicalExtendSecond380 (A p)).apply_symm_apply y)

/-- Both own gauges are kept exactly at their original marked labels. -/
theorem physical_row_gauge_pair_membership380
    (A : U → (B → ℂ) ≃ₗ[ℂ] (B → ℂ)) (p : U) (i : I)
    (S : Submodule ℂ (U → B ⊕ I → ℂ)) (x : U → ℂ) (y : B ⊕ I → ℂ) :
    (x,physicalExtendSecond380 (A p) y) ∈ literalCrossDomain320 p (.inr i)
      (S.map (physicalRowGauge380 A).toLinearMap) ↔
    (x,y) ∈ literalCrossDomain320 p (.inr i) S := by
  change ((literalCrossMap320 p (.inr i) (x,physicalExtendSecond380 (A p) y) ∈
      S.map (physicalRowGauge380 A).toLinearMap ∧ x p = 0) ∧ y (.inr i) = 0) ↔
    ((literalCrossMap320 p (.inr i) (x,y) ∈ S ∧ x p = 0) ∧ y (.inr i) = 0)
  rw [← physical_row_gauge_cross380 A p i,Submodule.mem_map_equiv,
    LinearEquiv.symm_apply_apply]

#print axioms physical_row_gauge_preserves_record380
#print axioms physical_row_gauge_incidence380
#print axioms physical_row_gauge_preserves_pair380
#print axioms physical_row_gauge_pair_membership380
end
end RectangularH3.FortyEight.SmallWide
