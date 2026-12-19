import CoreFanWeightedActualOutside373
import CoreFanOutsideCoefficient362
import CoreFanPhysicalMarkFrame343
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The outside roots span the first factor on the same principal open
as the exact relation-coefficient symmetry. Only the actual moving
radial constraint remains as an input to eliminate outside correction. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial RectangularH3.Contact
open scoped Matrix TensorProduct
noncomputable section
variable {a b c r : ℕ} {I J T : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype T] [DecidableEq T]
local notation "A" => Arm293 a b c r

omit [Fintype T] [DecidableEq T] in
theorem fan_weighted_outside_spanning374 {σ : Type*} (μ : A ↪ σ)
    (t : T → Fin r) (ab : a≤b) (f : Fin a ↪ {i : Fin r // i ∉ Set.range t}) :
    Generic (fun x : σ → ℂ =>
      Submodule.span ℂ (Set.range (fun i : {i : Fin r // i ∉ Set.range t} =>
        (literalMarkOf294 (x ∘ μ)).x i.val)) = ⊤) := by
  let h := f.trans (Function.Embedding.subtype _)
  apply (physical_literal_frame_open343 μ h le_rfl ab).mono
  intro x hx
  have hBasis := hx.1.span_eq_top_of_card_eq_finrank' (by simp [Module.finrank_fintype_fun_eq_card])
  apply top_unique
  rw [← hBasis]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨f i,rfl⟩

theorem fan_weighted_actual_no_outside374
    (e : I ⊕ J ≃ Fiber293 a b c) (t : T → Fin r)
    (hD : fanRawPolyDen307 (r:=r) e ≠ 0)
    (ab : a≤b) (f : Fin a ↪ {i : Fin r // i ∉ Set.range t}) :
    Generic (fun x : A ⊕ J → ℂ =>
      let X := (literalMarkOf294 (x ∘ Sum.inl)).x
      let M := (fanWeightedActualRel372 Sum.inl (fanRawWord307 e) t).map (eval x)
      let Rel := {u : FanRelCols372 T a b c r → ℂ // M *ᵥ u = 0}
      ∀ G : Module.Dual ℂ ((Fin a → ℂ) ⊗[ℂ] (Fin b → ℂ)), G ≠ 0 →
        (∀ u : Rel, ∀ i : Fin r, i ∉ Set.range t → u.val (.inr i) ≠ 0 →
          ∀ y : Fin b → ℂ, G (X i ⊗ₜ[ℂ] y)=0) →
        ∀ u : Rel, ∀ i : Fin r, i ∉ Set.range t → u.val (.inr i)=0) := by
  classical
  apply ((fan_weighted_actual_outside_open373 e t hD).and
    (fan_weighted_outside_spanning374 Function.Embedding.inl t ab f)).mono
  intro x hx
  dsimp only
  intro G hG hMove
  let M := (fanWeightedActualRel372 Sum.inl (fanRawWord307 e) t).map (eval x)
  let Rel := {u : FanRelCols372 T a b c r → ℂ // M *ᵥ u = 0}
  exact fan_outside_coeff_zero_of_spanning_marks362 _ _ (fun (u : Rel) i => u.val (.inr i))
    G hG hx.2 hMove (fun u i j hi hj hu => by
      obtain ⟨v,hv,hv'⟩ := hx.1.2 ⟨i,hi⟩ ⟨j,hj⟩ ⟨u.val,u.property,hu⟩
      exact ⟨⟨v,hv⟩,hv'⟩)

#print axioms fan_weighted_outside_spanning374
#print axioms fan_weighted_actual_no_outside374
end
end RectangularH3.FortyEight.SmallWide
