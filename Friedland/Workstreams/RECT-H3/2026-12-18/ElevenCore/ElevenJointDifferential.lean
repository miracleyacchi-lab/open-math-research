import ElevenIncidenceDifferential

namespace RectangularH3.ElevenCore

abbrev ProductVariation (m : ℕ) := (Fin 8 → ℂ) × (Fin m → ℂ)

abbrev JointVariation (m r : ℕ) (V : Type*)
    [AddCommGroup V] [Module ℂ V] :=
  (Ambient m →ₗ[ℂ] V) × (Fin r → ProductVariation m)

/-- A marked row of the ambient tensor space. -/
noncomputable def rowEmbedding (m : ℕ) (i : Fin 6) :
    (Fin m → ℂ) →ₗ[ℂ] Ambient m where
  toFun b := pureCoordinates (Pi.single (⟨i.val,by omega⟩ : Fin 8) 1) b
  map_add' b c := by ext p; simp [pureCoordinates, mul_add]
  map_smul' t b := by ext p; simp [pureCoordinates]; ring

/-- The same quotient-map variation is used in every incidence equation
and every marked row. P projects to the corresponding row quotient. -/
noncomputable def jointDifferential {m r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (F : Ambient m →ₗ[ℂ] V)
    (a : Fin r → Fin 8 → ℂ) (b : Fin r → Fin m → ℂ)
    (P : Fin 6 → V →ₗ[ℂ] V) :
    JointVariation m r V →ₗ[ℂ]
      ((Fin r → V) × (Fin 6 → (Fin m → ℂ) →ₗ[ℂ] V)) where
  toFun d := (fun j => incidenceDifferential F (a j) (b j) (d.1,d.2 j),
    fun i => (P i).comp (d.1.comp (rowEmbedding m i)))
  map_add' d e := by
    apply Prod.ext
    · funext j
      exact (incidenceDifferential F (a j) (b j)).map_add (d.1,d.2 j) (e.1,e.2 j)
    · funext i
      ext v
      simp
  map_smul' c d := by
    apply Prod.ext
    · funext j
      exact (incidenceDifferential F (a j) (b j)).map_smul c (d.1,d.2 j)
    · funext i
      ext v
      simp

theorem jointDifferential_pure_product {m r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (F : Ambient m →ₗ[ℂ] V)
    (a : Fin r → Fin 8 → ℂ) (b : Fin r → Fin m → ℂ)
    (P : Fin 6 → V →ₗ[ℂ] V) (d : Fin r → ProductVariation m) :
    jointDifferential F a b P (0,d) =
      (fun j => F (productDifferential (a j) (b j) (d j)),0) := by
  apply Prod.ext
  · funext j
    exact incidenceDifferential_product F (a j) (b j) (d j)
  · funext i
    ext v
    simp [jointDifferential]

theorem jointDifferential_pure_map {m r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (F G : Ambient m →ₗ[ℂ] V)
    (a : Fin r → Fin 8 → ℂ) (b : Fin r → Fin m → ℂ)
    (P : Fin 6 → V →ₗ[ℂ] V) :
    jointDifferential F a b P (G,0) =
      (fun j => G (pureCoordinates (a j) (b j)),
        fun i => (P i).comp (G.comp (rowEmbedding m i))) := by
  apply Prod.ext
  · funext j
    exact incidenceDifferential_map F G (a j) (b j)
  · rfl

#print axioms jointDifferential_pure_product
#print axioms jointDifferential_pure_map

end RectangularH3.ElevenCore
