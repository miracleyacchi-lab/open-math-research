import ElevenGlobalCoordinateCalculus

namespace RectangularH3.ElevenCore

variable {I : Type*} [Fintype I] [DecidableEq I]

def flattenColumns (n : I → ℕ) :
    ColumnSpace n ≃ₗ[ℂ] ((Σ s, Fin (n s)) → ℂ) where
  toFun b p := b p.1 p.2
  invFun b s w := b ⟨s,w⟩
  left_inv b := rfl
  right_inv b := by funext p; cases p; rfl
  map_add' a b := rfl
  map_smul' c a := rfl

def flattenAmbient (n : I → ℕ) :
    BlockAmbient n ≃ₗ[ℂ] ((Fin 8 × (Σ s, Fin (n s))) → ℂ) where
  toFun b p := b p.2.1 (p.1,p.2.2)
  invFun b s p := b (p.1,⟨s,p.2⟩)
  left_inv b := by funext s p; cases p; rfl
  right_inv b := by funext p; rcases p with ⟨u,s,w⟩; rfl
  map_add' a b := rfl
  map_smul' c a := rfl

theorem flatten_pure (n : I → ℕ) (a : Fin 8 → ℂ) (b : ColumnSpace n) :
    flattenAmbient n (fun s => pureCoordinates a (b s)) =
      coordinateTensor (Fin 8) (Σ s, Fin (n s)) a (flattenColumns n b) := by
  funext p
  rw [coordinateTensor_apply]
  rfl

theorem flatten_insert_pure (n : I → ℕ) (s : I)
    (a : Fin 8 → ℂ) (b : Fin (n s) → ℂ) :
    flattenAmbient n (blockInsert n s (pureCoordinates a b)) =
      coordinateTensor (Fin 8) (Σ t, Fin (n t)) a
        (flattenColumns n (columnInsert n s b)) := by
  rw [← flatten_pure]
  apply (flattenAmbient n).injective
  funext t p
  by_cases h : t = s
  · subst t
    simp [blockInsert, columnInsert, pureCoordinates]
  · simp [blockInsert, columnInsert, pureCoordinates, h]

#print axioms flatten_insert_pure
end RectangularH3.ElevenCore
