import CoreFanWeightedActualNoOutside374

/-! The outside-elimination result uses the actual matrix-valued dual
form, not a separate tensor coordinate copy. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap RectangularH3.Contact
open scoped Matrix TensorProduct
noncomputable section

variable {a b c r : ℕ} {I J T : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype T] [DecidableEq T]
local notation "A" => Arm293 a b c r

theorem fan_weighted_literal_no_outside378
    (e : I ⊕ J ≃ Fiber293 a b c) (t : T → Fin r)
    (hD : fanRawPolyDen307 (r:=r) e ≠ 0)
    (ab : a≤b) (f : Fin a ↪ {i : Fin r // i ∉ Set.range t}) :
    Generic (fun x : A ⊕ J → ℂ =>
      let X := (literalMarkOf294 (x ∘ Sum.inl)).x
      let M := (fanWeightedActualRel372 Sum.inl (fanRawWord307 e) t).map (eval x)
      let Rel := {u : FanRelCols372 T a b c r → ℂ // M *ᵥ u = 0}
      ∀ G : Module.Dual ℂ (Fin a × Fin b → ℂ), G ≠ 0 →
        (∀ u : Rel, ∀ i : Fin r, i ∉ Set.range t → u.val (.inr i) ≠ 0 →
          ∀ y : Fin b → ℂ, G (fun p => X i p.1 * y p.2)=0) →
        ∀ u : Rel, ∀ i : Fin r, i ∉ Set.range t → u.val (.inr i)=0) := by
  classical
  apply ((fan_weighted_actual_outside_open373 e t hD).and
    (fan_weighted_outside_spanning374 Function.Embedding.inl t ab f)).mono
  intro x hx
  dsimp only
  intro G hG hMove u o ho
  by_contra hnon
  apply hG
  let X := (literalMarkOf294 (x ∘ Sum.inl)).x
  have hOuter (z : Fin a → ℂ) (y : Fin b → ℂ) :
      G (fun p => z p.1*y p.2)=0 := by
    let m : (Fin a → ℂ) →ₗ[ℂ] (Fin a × Fin b → ℂ) :=
      { toFun := fun v p => v p.1*y p.2
        map_add' := by intro v w; funext p; exact add_mul _ _ _
        map_smul' := by intro k v; funext p; exact mul_assoc _ _ _ }
    let L := G.comp m
    have htop : (⊤ : Submodule ℂ (Fin a → ℂ)) ≤ ker L := by
      rw [← hx.2,Submodule.span_le]
      rintro _ ⟨⟨j,hj⟩,rfl⟩
      obtain ⟨v,hv,hv'⟩ := hx.1.2 ⟨o,ho⟩ ⟨j,hj⟩ ⟨u.1,u.2,hnon⟩
      exact hMove ⟨v,hv⟩ j hj hv' y
    exact htop (by simp : z ∈ (⊤ : Submodule ℂ (Fin a → ℂ)))
  apply (Pi.basisFun ℂ (Fin a × Fin b)).ext
  intro p
  have h := hOuter (Pi.single p.1 1) (Pi.single p.2 1)
  have he : (fun q : Fin a × Fin b => (Pi.single p.1 1 : Fin a → ℂ) q.1 * (Pi.single p.2 1 : Fin b → ℂ) q.2) =
      (Pi.single p 1 : Fin a × Fin b → ℂ) := by
    funext q
    by_cases h₁ : p.1=q.1 <;> by_cases h₂ : p.2=q.2 <;>
      simp [Pi.single_apply,Prod.ext_iff,h₁,h₂]
  rw [he] at h
  simpa only [Pi.basisFun_apply,LinearMap.zero_apply] using h

#print axioms fan_weighted_literal_no_outside378
end
end RectangularH3.FortyEight.SmallWide
