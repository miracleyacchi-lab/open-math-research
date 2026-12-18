import ElevenProductDifferential

namespace RectangularH3.ElevenCore

/-- Differential of the incidence equation F(a ⊗ b)=0.
The quotient map itself is allowed to vary. -/
noncomputable def incidenceDifferential {m : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (F : Ambient m →ₗ[ℂ] V) (a : Fin 8 → ℂ) (b : Fin m → ℂ) :
    ((Ambient m →ₗ[ℂ] V) × ((Fin 8 → ℂ) × (Fin m → ℂ))) →ₗ[ℂ] V where
  toFun d := d.1 (pureCoordinates a b) + F (productDifferential a b d.2)
  map_add' d e := by simp [map_add]; abel
  map_smul' c d := by simp [map_smul, smul_add]

theorem incidenceDifferential_map {m : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (F G : Ambient m →ₗ[ℂ] V) (a : Fin 8 → ℂ) (b : Fin m → ℂ) :
    incidenceDifferential F a b (G,0) = G (pureCoordinates a b) := by
  simp [incidenceDifferential]

theorem incidenceDifferential_product {m : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (F : Ambient m →ₗ[ℂ] V) (a : Fin 8 → ℂ) (b : Fin m → ℂ)
    (d : (Fin 8 → ℂ) × (Fin m → ℂ)) :
    incidenceDifferential F a b (0,d) = F (productDifferential a b d) := by
  simp [incidenceDifferential]

/-- Exact expansion of the varying incidence equation, through degree three. -/
theorem incidence_expansion {m : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (F G : Ambient m →ₗ[ℂ] V)
    (a u : Fin 8 → ℂ) (b v : Fin m → ℂ) (t : ℂ) :
    (F+t • G) (pureCoordinates (a+t • u) (b+t • v)) =
      F (pureCoordinates a b) +
      t • incidenceDifferential F a b (G,(u,v)) +
      (t*t) • (F (pureCoordinates u v) + G (productDifferential a b (u,v))) +
      (t*t*t) • G (pureCoordinates u v) := by
  rw [product_first_order]
  simp [incidenceDifferential, map_add, map_smul, smul_add, smul_smul]
  abel

#print axioms incidenceDifferential_map
#print axioms incidenceDifferential_product
#print axioms incidence_expansion

end RectangularH3.ElevenCore
