import X2QuarticNativeCompensation0245

namespace RectangularH3.X2

/-- One genuine original x table for all owners of the short branch.
The next owner's base is literally the current owner's head, and its
tilt is the same actual two-outgoing velocity used in its own secant.
No independently chosen first factors are attached to the correction. -/
theorem short_original_first_axis1741
    {a r : ℕ} {G : Type*} {B E : G → Type*}
    (site : (Σ g, B g ⊕ E g) ↪ Fin r)
    (axis : G → Fin a) (next outA outB : G → G)
    (s₀ s₁ v : ∀ g, B g ⊕ E g → ℂ) (η θ ρ : ℂ) :
    let δ := η*θ*ρ
    let e (g : G) : Fin a → ℂ := Pi.single (axis g) 1
    let s (g : G) (h : B g⊕E g) := s₀ g h + η * s₁ g h
    let vel (g : G) (h : B g⊕E g) (j : Fin a) :=
      v g h * e (outA g) j + Sum.elim (fun _ : B g => 0) (fun _ : E g => η⁻¹) h * e (outB g) j
    let tilt (g : G) (h : B (next g)⊕E (next g)) (j : Fin a) :=
      s (next g) h * e (next (next g)) j + θ * vel (next g) h j
    ∃ x : Fin r→Fin a→ℂ,
      (∀ g h i, x (site ⟨g,h⟩) i =
        e g i + δ * (s g h * e (next g) i + θ * vel g h i)) ∧
      ∀ g h i, x (site ⟨next g,h⟩) i = e (next g) i + δ * tilt g h i := by
  intro δ e s vel tilt
  let localx (q : Σ g, B g⊕E g) : Fin a→ℂ := fun i =>
    e q.1 i + δ * (s q.1 q.2 * e (next q.1) i + θ * vel q.1 q.2 i)
  let x : Fin r→Fin a→ℂ := Function.extend site localx (fun _ => 0)
  have hx (g : G) (h : B g⊕E g) : x (site ⟨g,h⟩) = localx ⟨g,h⟩ :=
    site.injective.extend_apply localx _ _
  exact ⟨x,fun g h i => congrFun (hx g h) i,fun g h i => congrFun (hx (next g) h) i⟩

#print axioms short_original_first_axis1741
end RectangularH3.X2
