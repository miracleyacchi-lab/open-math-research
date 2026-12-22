import X2NearTaggedPhysical1237

namespace RectangularH3.X2

variable {a r : ℕ} {G : Type*} {H : G → Type*} {n : G → ℕ}

/-- One x factor on the original point roster. Next-owner occurrences
read the already assigned point via its owner label, never by choosing
a second x value for that point. Unused labels retain x₀. -/
theorem near_first_factor_roster1237
    (recv : G → Fin a) (next : G → G) (base : G → Fin a → ℂ)
    (p : (g : G) → H g → Fin r) (pn : (g : G) → Fin (n g) → Fin r)
    (label : (g : G) → Fin (n g) → H (next g))
    (hp : Function.Injective (fun i : Σ g, H g => p i.1 i.2))
    (hNext : ∀ g j, pn g j = p (next g) (label g j))
    (s : (g : G) → H g → ℂ) (θ : ℂ) (x₀ : Fin r → Fin a → ℂ) :
    ∃ tilt : (g : G) → Fin (n g) → Fin a → ℂ,
      ∀ ρ : ℂ, ∃ x : Fin r → Fin a → ℂ,
        (∀ g j i, x (p g j) i = base g i + (θ * ρ) *
          (s g j * base (next g) i +
            θ * (quarticSpeed0203 (s g j) * (Pi.single (recv g) 1 : Fin a → ℂ) i))) ∧
        (∀ g j i, x (pn g j) i = base (next g) i + (θ * ρ) * tilt g j i) ∧
        ∀ pt, pt ∉ Set.range (fun i : Σ g, H g => p i.1 i.2) → x pt = x₀ pt := by
  classical
  let D (g : G) (j : H g) (i : Fin a) :=
    s g j * base (next g) i + θ *
      (quarticSpeed0203 (s g j) * (Pi.single (recv g) 1 : Fin a → ℂ) i)
  refine ⟨fun g j => D (next g) (label g j), ?_⟩
  intro ρ
  let f (u : Σ g, H g) (i : Fin a) := base u.1 i + (θ * ρ) * D u.1 u.2 i
  let e (u : Σ g, H g) := p u.1 u.2
  let x (pt : Fin r) := if hu : ∃ u, e u = pt then f hu.choose else x₀ pt
  have h (u : Σ g, H g) : x (e u) = f u := by
    have h' : ∃ v, e v = e u := ⟨u,rfl⟩
    exact (dif_pos h').trans (congrArg f (hp h'.choose_spec))
  refine ⟨x, fun g j i => congrFun (h ⟨g,j⟩) i, ?_, ?_⟩
  · intro g j i
    rw [hNext g j]
    exact congrFun (h ⟨next g,label g j⟩) i
  · intro pt ht
    exact dif_neg ht

#print axioms near_first_factor_roster1237
end RectangularH3.X2
