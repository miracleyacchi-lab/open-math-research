import ElevenFlattenCoordinates

namespace RectangularH3.ElevenCore

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {V : I → Type*} [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)]

theorem flattened_incidence_derivative
    (n r : I → ℕ)
    (F : ∀ t, Ambient (n t) →ₗ[ℂ] V t)
    (a : ∀ s, Fin (r s) → Fin 8 → ℂ)
    (b : ∀ s, Fin (r s) → Fin (n s) → ℂ)
    (d : GlobalVariation (V := V) n r)
    (s : I) (j : Fin (r s)) :
    let e := flattenAmbient n
    let G := d.1.comp e.symm.toLinearMap
    let Q := (globalQuotient n F).comp e.symm.toLinearMap
    G (coordinateTensor (Fin 8) (Σ t, Fin (n t))
      (a s j) (flattenColumns n (columnInsert n s (b s j)))) +
    Q (coordinateTensor (Fin 8) (Σ t, Fin (n t))
      (d.2 s j).1 (flattenColumns n (columnInsert n s (b s j))) +
      coordinateTensor (Fin 8) (Σ t, Fin (n t))
      (a s j) (flattenColumns n (d.2 s j).2)) =
      globalIncidenceDifferential n r F a b d s j := by
  dsimp only
  rw [← flatten_insert_pure, ← flatten_insert_pure, ← flatten_pure]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← map_add,
    LinearEquiv.symm_apply_apply]
  rfl

#print axioms flattened_incidence_derivative

end RectangularH3.ElevenCore
