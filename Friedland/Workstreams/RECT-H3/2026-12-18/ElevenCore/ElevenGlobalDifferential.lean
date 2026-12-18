import ElevenJointSurjectivity

namespace RectangularH3.ElevenCore

open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (n r : I → ℕ)
variable {V : I → Type*} [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)]

abbrev GlobalVariation :=
  (BlockAmbient n →ₗ[ℂ] (∀ t, V t)) ×
    (∀ s, Fin (r s) → ((Fin 8 → ℂ) × ColumnSpace n))

/-- A product supported in one column block can vary its second factor
in every column block, not merely its original support. -/
noncomputable def globalIncidenceDifferential
    (F : ∀ t, Ambient (n t) →ₗ[ℂ] V t)
    (a : ∀ s, Fin (r s) → Fin 8 → ℂ)
    (b : ∀ s, Fin (r s) → Fin (n s) → ℂ) :
    GlobalVariation (V := V) n r →ₗ[ℂ] (∀ s, Fin (r s) → ∀ t, V t) where
  toFun d s j :=
    d.1 (blockInsert n s (pureCoordinates (a s j) (b s j))) +
    globalQuotient n F
      (blockInsert n s (pureCoordinates (d.2 s j).1 (b s j)) +
        fun t => pureCoordinates (a s j) ((d.2 s j).2 t))
  map_add' d e := by
    funext s j t
    simp [globalQuotient, pureCoordinates, add_mul, mul_add, map_add]
    abel
  map_smul' c d := by
    funext s j t
    simp [globalQuotient, pureCoordinates, map_smul, smul_add, mul_assoc, mul_left_comm]

noncomputable def globalMarkedDifferential
    (S : ∀ t, Fin 6 → Submodule ℂ (V t)) :
    GlobalVariation (V := V) n r →ₗ[ℂ] GlobalQuotientMarkedOutput n S where
  toFun d := globalQuotientMarked n S d.1
  map_add' d e := by
    funext s t i
    ext v
    simp [globalQuotientMarked]
  map_smul' c d := by
    funext s t i
    ext v
    simp [globalQuotientMarked]

theorem globalMarkedDifferential_surjective
    (S : ∀ t, Fin 6 → Submodule ℂ (V t)) :
    Function.Surjective (globalMarkedDifferential n r S) := by
  intro f
  obtain ⟨G,hG⟩ := globalQuotientMarked_surjective n S f
  exact ⟨(G,0),hG⟩

noncomputable def actualJointDifferential
    (F : ∀ t, Ambient (n t) →ₗ[ℂ] V t)
    (a : ∀ s, Fin (r s) → Fin 8 → ℂ)
    (b : ∀ s, Fin (r s) → Fin (n s) → ℂ)
    (S : ∀ t, Fin 6 → Submodule ℂ (V t)) :=
  (globalIncidenceDifferential n r F a b).prod (globalMarkedDifferential n r S)

#print axioms globalMarkedDifferential_surjective

end RectangularH3.ElevenCore
