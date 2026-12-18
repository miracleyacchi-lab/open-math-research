import ElevenConcreteCoordinateEquality

namespace RectangularH3.ElevenCore

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {V : I → Type*} [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)]

theorem flat_marked_affine_numerator
    (n r : I → ℕ)
    (F : ∀ t, Ambient (n t) →ₗ[ℂ] V t)
    (S : ∀ t, Fin 6 → Submodule ℂ (V t))
    (hS : ∀ t i v, F t (rowEmbedding (n t) i v) ∈ S t i)
    (d : FlatVariation (V := V) n r)
    (s t : I) (i : Fin 6) (v : Fin (n s) → ℂ) :
    (S t i).mkQ
      ((((globalQuotient n F).comp (flattenAmbient n).symm.toLinearMap) + d.1)
        (flattenAmbient n (blockInsert n s (rowEmbedding (n s) i v))) t) =
      flatMarked n r S d s t i v := by
  classical
  rw [flatMarked_apply]
  simp only [LinearMap.add_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Pi.add_apply, map_add]
  have hz : (S t i).mkQ
      (globalQuotient n F (blockInsert n s (rowEmbedding (n s) i v)) t) = 0 := by
    by_cases h : t = s
    · subst t
      apply Submodule.Quotient.mk_eq_zero.mpr
      simpa [globalQuotient, blockInsert] using hS s i v
    · simp [globalQuotient, blockInsert, Pi.single_eq_of_ne h]
  rw [hz,zero_add]

theorem concrete_flat_marked_affine_numerator
    (typ : I → Fin 5) (x : ProductVariable I → ℂ)
    (d : FlatVariation (V := ConcreteQuotient typ x)
      (fun t => blockWidth (typ t))
      (fun t => 8 * blockWidth (typ t) - blockHeight (typ t)))
    (s t : I) (i : Fin 6) (v : Fin (blockWidth (typ s)) → ℂ) :
    (concreteMarkedSpace typ x t i).mkQ
      ((flattenedQuotient typ x + d.1)
        (flattenAmbient _ (blockInsert _ s (rowEmbedding _ i v))) t) =
      flatMarked _ _ (concreteMarkedSpace typ x) d s t i v := by
  apply flat_marked_affine_numerator
  intro t i v
  exact ⟨v,rfl⟩

end RectangularH3.ElevenCore
