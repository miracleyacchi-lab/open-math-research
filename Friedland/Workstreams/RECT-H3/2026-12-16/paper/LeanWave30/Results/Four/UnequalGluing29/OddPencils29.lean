import BilPencil28

/-! Moving between two unrelated injective endpoint conditions. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym
noncomputable section
variable {I J W V : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]

theorem along (F G : (I → ℂ) →ₗ[ℂ] W) (w : ℂ)
    (h : ∀ v, F v+w • G v=0 → v=0) :
    Contact.Generic (fun x : Unit → ℂ => ∀ v, F v+x () • G v=0 → v=0) := by
  have hi : Function.Injective (F+w • G) := by
    intro v u hu
    apply sub_eq_zero.mp
    apply h
    change (F+w • G) (v-u)=0
    rw [map_sub,hu,sub_self]
  obtain ⟨H,hH⟩ := (F+w • G).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have he (z : ℂ) (v : I → ℂ) :
      H (F v)+z • H (G v) = H (F v+z • G v) := by rw [map_add,map_smul]
  refine (pencil_open (H.comp F) (H.comp G) w ?_).mono ?_
  · intro v hv
    simp only [LinearMap.comp_apply,he] at hv
    exact (DFunLike.congr_fun hH v).symm.trans hv
  · intro x hx v hv
    apply hx
    rw [LinearMap.comp_apply,LinearMap.comp_apply,he,hv,map_zero]

theorem two (F G : (I → ℂ) →ₗ[ℂ] W) (A B : (J → ℂ) →ₗ[ℂ] V)
    (hf : ∀ v, F v=0 → v=0) (hb : ∀ v, B v=0 → v=0) :
    ∃ e : ℂ, (∀ v, F v+e • ((G-F) v)=0 → v=0) ∧
              (∀ v, A v+e • ((B-A) v)=0 → v=0) := by
  have h₀ := along F (G-F) 0 (by simpa using hf)
  have h₁ := along A (B-A) 1 (by simpa using hb)
  let _ : Infinite ℂ := Infinite.of_injective (fun d : ℕ => (d : ℂ)) Nat.cast_injective
  obtain ⟨x,ha,hc⟩ := (h₀.and h₁).nonempty
  exact ⟨x (),ha,hc⟩

#print axioms along
#print axioms two
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym
