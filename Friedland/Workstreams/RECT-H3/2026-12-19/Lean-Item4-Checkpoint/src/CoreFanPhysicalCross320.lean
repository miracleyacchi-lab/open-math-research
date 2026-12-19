import CoreFanLowPhysical319
import CoreFanLiteralCross286

namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
open scoped BigOperators
noncomputable section
variable {U V I : Type*} [Fintype I]
  [DecidableEq U] [DecidableEq V]
variable {n m : ℕ}

/-- On the physical common mark frame, projective pair velocities have
both own coordinates zero. Their unquotiented sum is the actual cross. -/
def literalCrossMap320 (p : U) (q : V) :
    ((U → ℂ) × (V → ℂ)) →ₗ[ℂ] (U → V → ℂ) where
  toFun z u v := (if p=u then z.2 v else 0) + (if q=v then z.1 u else 0)
  map_add' := by
    intros
    funext u v
    by_cases h1 : p=u <;> by_cases h2 : q=v <;> simp [h1,h2]
    all_goals ring
  map_smul' := by
    intros
    funext u v
    by_cases h1 : p=u <;> by_cases h2 : q=v <;> simp [h1,h2]
    all_goals ring

def literalCrossDomain320 (p : U) (q : V) (S : Submodule ℂ (U → V → ℂ)) :
    Submodule ℂ ((U → ℂ) × (V → ℂ)) :=
  S.comap (literalCrossMap320 p q) ⊓
    ker ((LinearMap.proj p).comp (LinearMap.fst ℂ (U → ℂ) (V → ℂ))) ⊓
    ker ((LinearMap.proj q).comp (LinearMap.snd ℂ (U → ℂ) (V → ℂ)))

/-- The same low-receipt second-factor rank test forces simultaneous
independence of real cross columns in the prequotient cell record. -/
theorem physical_low_cross320 [DecidableEq I]
    (first : I ↪ U) (second : I ↪ V)
    (S : Submodule ℂ (U → V → ℂ))
    (other : ∀ i : I, Fin n ≃ {j : I // j ≠ i})
    {W : I → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (Q : ∀ i, (V → ℂ) →ₗ[ℂ] W i)
    (hQ : ∀ i (z : literalCrossDomain320 (first i) (second i) S), Q i z.val.2 = 0)
    (hOwn : ∀ i, Q i (Pi.single (second i) 1) = 0)
    (hOther : ∀ i, LinearIndependent ℂ
      (fun j => Q i (Pi.single (second (other i j).val) 1)))
    (hDim : ∀ i, m ≤ finrank ℂ ↥(literalCrossDomain320 (first i) (second i) S)) :
    ∃ base : ∀ i, Fin m → literalCrossDomain320 (first i) (second i) S,
      (∀ i, LinearIndependent ℂ (base i)) ∧
      LinearIndependent ℂ (fun ij : I × Fin m =>
        literalCrossMap320 (first ij.1) (second ij.1) (base ij.1 ij.2).val) := by
  classical
  choose bases hb using fun i => exists_linearIndependent_of_le_finrank (hDim i)
  refine ⟨bases,hb,?_⟩
  let B := fun i => ↥(literalCrossDomain320 (first i) (second i) S)
  let A (i : I) : B i →ₗ[ℂ] (U → ℂ) := (LinearMap.fst ℂ _ _).comp
    (literalCrossDomain320 (first i) (second i) S).subtype
  let C (i : I) : B i →ₗ[ℂ] (V → ℂ) := (LinearMap.snd ℂ _ _).comp
    (literalCrossDomain320 (first i) (second i) S).subtype
  apply core_literal_cross_independent286 first second A C _ _ bases hb
  · intro i z hA hC
    apply Subtype.ext
    exact Prod.ext hA hC
  · intro i z hz
    change z.val.2 = 0
    have hg : z.val.2 (second i) = 0 := LinearMap.mem_ker.mp z.property.2
    let others : Fin n → V → ℂ := fun j => Pi.single (second (other i j).val) 1
    have hr : z.val.2 ∈ (ℂ ∙ Pi.single (second i) 1) ⊔ Submodule.span ℂ (Set.range others) := by
      let c := fun j : Fin n => z.val.2 (second (other i j).val)
      have he : z.val.2 = ∑ j, c j • others j := by
        funext v
        by_cases h : v ∈ Set.range second
        · obtain ⟨k,rfl⟩ := h
          by_cases hk : k = i
          · subst k
            rw [hg,Finset.sum_apply]
            symm
            apply Finset.sum_eq_zero
            intro j _
            have hd : second i ≠ second (other i j).val :=
              fun h => (other i j).property (second.injective h).symm
            simp [others,hd]
          · let j := (other i).symm ⟨k,hk⟩
            have hj : (other i j).val = k := congrArg Subtype.val ((other i).apply_symm_apply ⟨k,hk⟩)
            rw [Finset.sum_apply,Finset.sum_eq_single j]
            · simp [c,others,hj]
            · intro t _ ht
              have hd : second k ≠ second (other i t).val := by
                intro h
                apply ht
                apply (other i).injective
                apply Subtype.ext
                exact (second.injective h).symm.trans hj.symm
              simp [others,hd]
            · simp
        · rw [show z.val.2 v = 0 from hz v h]
          rw [Finset.sum_apply]
          symm
          apply Finset.sum_eq_zero
          intro j _
          have hd : v ≠ second (other i j).val := fun he => h ⟨_,he.symm⟩
          simp [others,hd]
      apply Submodule.mem_sup_right
      exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨c,he.symm⟩
    exact fan_projective_second_supported_zero287 (Q i) (Pi.single (second i) 1)
      z.val.2 others (LinearMap.proj (second i)) (by simp) hg
      (hOwn i) (hQ i z) (hOther i) hr

#print axioms physical_low_cross320
end
end RectangularH3.FortyEight.SmallWide
