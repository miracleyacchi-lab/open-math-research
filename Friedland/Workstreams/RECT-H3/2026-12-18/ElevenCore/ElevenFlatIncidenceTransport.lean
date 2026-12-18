import ElevenFlattenVariation

namespace RectangularH3.ElevenCore

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {V : I → Type*} [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)]

noncomputable def flatIncidence (n r : I → ℕ)
    (F : ∀ t, Ambient (n t) →ₗ[ℂ] V t)
    (a : ∀ s, Fin (r s) → Fin 8 → ℂ)
    (b : ∀ s, Fin (r s) → Fin (n s) → ℂ) :=
  (globalIncidenceDifferential n r F a b).comp
    (flattenVariation (V := V) n r).symm.toLinearMap

theorem flatIncidence_apply
    (n r : I → ℕ)
    (F : ∀ t, Ambient (n t) →ₗ[ℂ] V t)
    (a : ∀ s, Fin (r s) → Fin 8 → ℂ)
    (b : ∀ s, Fin (r s) → Fin (n s) → ℂ)
    (d : FlatVariation (V := V) n r)
    (s : I) (j : Fin (r s)) :
    flatIncidence n r F a b d s j =
      d.1 (coordinateTensor (Fin 8) (Σ t, Fin (n t))
        (a s j) (flattenColumns n (columnInsert n s (b s j)))) +
      ((globalQuotient n F).comp (flattenAmbient n).symm.toLinearMap)
        (coordinateTensor (Fin 8) (Σ t, Fin (n t))
          (d.2 ⟨s,j⟩).1 (flattenColumns n (columnInsert n s (b s j))) +
         coordinateTensor (Fin 8) (Σ t, Fin (n t))
          (a s j) (d.2 ⟨s,j⟩).2) := by
  let e := flattenVariation (V := V) n r
  have h := flattened_incidence_derivative n r F a b (e.symm d) s j
  have hd := e.apply_symm_apply d
  have h1 := congrArg Prod.fst hd
  have h2 := congrFun (congrArg Prod.snd hd) ⟨s,j⟩
  change ((e.symm d).1.comp (flattenAmbient n).symm.toLinearMap) = d.1 at h1
  change ((e.symm d).2 s j |>.1, flattenColumns n ((e.symm d).2 s j).2) = d.2 ⟨s,j⟩ at h2
  have ha := congrArg Prod.fst h2
  have hb := congrArg Prod.snd h2
  change globalIncidenceDifferential n r F a b (e.symm d) s j = _
  rw [← h]
  rw [h1,ha,hb]

#print axioms flatIncidence_apply
end RectangularH3.ElevenCore
