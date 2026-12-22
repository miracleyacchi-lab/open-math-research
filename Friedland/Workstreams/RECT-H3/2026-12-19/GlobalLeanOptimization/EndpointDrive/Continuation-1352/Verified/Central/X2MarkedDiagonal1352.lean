import X2SlopeLabelOrbit0113

namespace RectangularH3.X2
open Module Submodule
variable {k F E : Type*} [Field k]

/-- In the physical formula the reciprocal diagonal acts on coefficient
vectors supported on basics. Extend it by one on extra slots; trying
to invert the star label's difference from itself would otherwise
break the full-coordinate injectivity premise of the (77) consumer. -/
def markedPhysicalDiagonal1352 (s : F ⊕ E → k) (t : k) :
    (F ⊕ E → k) →ₗ[k] (F ⊕ E → k) :=
  coordinateDiagonal (Sum.elim (slopeDiagonal0113 s t ∘ Sum.inl) (fun _ => 1))

theorem marked_physical_diagonal_read1352 (s : F ⊕ E → k) (t : k)
    (hsep : ∀ l : F, s (.inl l)≠t) :
    Function.Injective (markedPhysicalDiagonal1352 s t) ∧
      ∀ u : F ⊕ E → k, (∀ l : E,u (.inr l)=0) →
        markedPhysicalDiagonal1352 s t u = coordinateDiagonal (slopeDiagonal0113 s t) u := by
  constructor
  · intro x y h
    funext l
    cases l with
    | inl f =>
      have he := congrFun h (.inl f)
      change (s (.inl f)-t)⁻¹*x (.inl f)=(s (.inl f)-t)⁻¹*y (.inl f) at he
      exact mul_left_cancel₀ (inv_ne_zero (sub_ne_zero.mpr (hsep f))) he
    | inr e =>
      have he := congrFun h (.inr e)
      change (1:k)*x (.inr e)=1*y (.inr e) at he
      simpa only [one_mul] using he
  · intro u hu
    funext l
    cases l with
    | inl f => rfl
    | inr e =>
      change (1:k)*u (.inr e)=(s (.inr e)-t)⁻¹*u (.inr e)
      rw [hu,mul_zero,mul_zero]

/-- The change of the extension leaves not only the actual columns but
also the projected physical subspace invariant. -/
theorem marked_physical_diagonal_map1352 (s : F ⊕ E → k) (t : k)
    (hsep : ∀ l : F, s (.inl l)≠t) (W : Submodule k (F ⊕ E → k))
    (hW : ∀ u ∈ W,∀ l : E,u (.inr l)=0) :
    W.map (markedPhysicalDiagonal1352 s t) = W.map (coordinateDiagonal (slopeDiagonal0113 s t)) := by
  have h := (marked_physical_diagonal_read1352 s t hsep).2
  ext u
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v,hv,(h v (hW v hv)).symm⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v,hv,h v (hW v hv)⟩

#print axioms marked_physical_diagonal_read1352
#print axioms marked_physical_diagonal_map1352
end RectangularH3.X2
