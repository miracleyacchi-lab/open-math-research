import ElevenDualSurjectivity

namespace RectangularH3.ElevenCore

/-- Differential of the bilinear product map at (a,b). -/
noncomputable def productDifferential {m : ℕ}
    (a : Fin 8 → ℂ) (b : Fin m → ℂ) :
    ((Fin 8 → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] Ambient m where
  toFun d := pureCoordinates d.1 b + pureCoordinates a d.2
  map_add' d e := by
    ext p
    simp [pureCoordinates, add_mul, mul_add]
    ring
  map_smul' c d := by
    ext p
    simp [pureCoordinates]
    ring

theorem productDifferential_left {m : ℕ}
    (a : Fin 8 → ℂ) (b : Fin m → ℂ) (u : Fin 8 → ℂ) :
    productDifferential a b (u,0) = pureCoordinates u b := by
  ext p
  simp [productDifferential, pureCoordinates]

theorem productDifferential_right {m : ℕ}
    (a : Fin 8 → ℂ) (b : Fin m → ℂ) (v : Fin m → ℂ) :
    productDifferential a b (0,v) = pureCoordinates a v := by
  ext p
  simp [productDifferential, pureCoordinates]

theorem productDifferential_annihilator {m : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (F : Ambient m →ₗ[ℂ] V) (β : V →ₗ[ℂ] ℂ)
    (a : Fin 8 → ℂ) (b : Fin m → ℂ)
    (h : β.comp (F.comp (productDifferential a b)) = 0) :
    (∀ u, β (F (pureCoordinates u b)) = 0) ∧
    (∀ v, β (F (pureCoordinates a v)) = 0) := by
  constructor
  · intro u
    have hh := LinearMap.congr_fun h (u,0)
    simpa [LinearMap.comp_apply, productDifferential_left] using hh
  · intro v
    have hh := LinearMap.congr_fun h (0,v)
    simpa [LinearMap.comp_apply, productDifferential_right] using hh

/-- Exact first-order expansion, including the quadratic remainder. -/
theorem product_first_order {m : ℕ}
    (a u : Fin 8 → ℂ) (b v : Fin m → ℂ) (t : ℂ) :
    pureCoordinates (a+t • u) (b+t • v) =
      pureCoordinates a b + t • productDifferential a b (u,v) +
        (t*t) • pureCoordinates u v := by
  ext p
  simp [pureCoordinates, productDifferential]
  ring

#print axioms productDifferential_annihilator
#print axioms product_first_order

end RectangularH3.ElevenCore
