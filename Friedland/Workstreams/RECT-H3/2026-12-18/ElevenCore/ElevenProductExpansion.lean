import ElevenActualPolynomialMap

namespace RectangularH3.ElevenCore

variable {I : Type*} [Fintype I] [DecidableEq I]

def columnInsert (n : I → ℕ) (s : I) (b : Fin (n s) → ℂ) :
    ColumnSpace n := fun t => if h : t = s then h.symm ▸ b else 0

theorem product_variation_expansion
    (n : I → ℕ) (s : I) (a u : Fin 8 → ℂ)
    (b : Fin (n s) → ℂ) (v : ColumnSpace n) (z : ℂ) :
    (fun t => pureCoordinates (a + z • u) (columnInsert n s b t + z • v t)) =
      blockInsert n s (pureCoordinates a b) +
      z • (blockInsert n s (pureCoordinates u b) +
        fun t => pureCoordinates a (v t)) +
      (z*z) • (fun t => pureCoordinates u (v t)) := by
  classical
  funext t p
  by_cases h : t = s
  · subst t
    simp [columnInsert, blockInsert, pureCoordinates, Pi.single_apply,
      add_mul, mul_add, smul_eq_mul]
    <;> ring
  · simp [columnInsert, blockInsert, pureCoordinates, Pi.single_apply,
      h, add_mul, mul_add, smul_eq_mul]
    <;> ring

variable {V : I → Type*} [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)]

theorem actual_first_coefficient
    (n r : I → ℕ)
    (F : ∀ t, Ambient (n t) →ₗ[ℂ] V t)
    (a : ∀ s, Fin (r s) → Fin 8 → ℂ)
    (b : ∀ s, Fin (r s) → Fin (n s) → ℂ)
    (d : GlobalVariation (V := V) n r) (s : I) (j : Fin (r s)) :
    d.1 (blockInsert n s (pureCoordinates (a s j) (b s j))) +
      globalQuotient n F (blockInsert n s (pureCoordinates (d.2 s j).1 (b s j)) +
        fun t => pureCoordinates (a s j) ((d.2 s j).2 t)) =
      globalIncidenceDifferential n r F a b d s j := rfl

#print axioms product_variation_expansion
#print axioms actual_first_coefficient
end RectangularH3.ElevenCore
