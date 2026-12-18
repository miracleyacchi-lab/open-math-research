import ElevenFlatIncidenceTransport

namespace RectangularH3.ElevenCore

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {V : I → Type*} [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)]

noncomputable def flatMarked (n r : I → ℕ)
    (S : ∀ t, Fin 6 → Submodule ℂ (V t)) :=
  (globalMarkedDifferential n r S).comp
    (flattenVariation (V := V) n r).symm.toLinearMap

theorem flatMarked_apply (n r : I → ℕ)
    (S : ∀ t, Fin 6 → Submodule ℂ (V t))
    (d : FlatVariation (V := V) n r)
    (s t : I) (i : Fin 6) (v : Fin (n s) → ℂ) :
    flatMarked n r S d s t i v =
      (S t i).mkQ
        (d.1 (flattenAmbient n (blockInsert n s (rowEmbedding (n s) i v))) t) := by
  rfl

theorem flat_joint_surjective (n r : I → ℕ)
    (F : ∀ t, Ambient (n t) →ₗ[ℂ] V t)
    (a : ∀ s, Fin (r s) → Fin 8 → ℂ)
    (b : ∀ s, Fin (r s) → Fin (n s) → ℂ)
    (S : ∀ t, Fin 6 → Submodule ℂ (V t))
    (h : Function.Surjective (actualJointDifferential n r F a b S)) :
    Function.Surjective ((flatIncidence n r F a b).prod (flatMarked n r S)) := by
  exact flattened_joint_surjectivity n r
    (globalIncidenceDifferential n r F a b)
    (globalMarkedDifferential n r S) h

#print axioms flatMarked_apply
#print axioms flat_joint_surjective
end RectangularH3.ElevenCore
