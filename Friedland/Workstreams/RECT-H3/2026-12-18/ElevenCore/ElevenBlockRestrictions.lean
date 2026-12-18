import ElevenOffDiagonalCotangent

namespace RectangularH3.ElevenCore

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (n : I → ℕ)

abbrev ColumnSpace := ∀ s : I, Fin (n s) → ℂ
abbrev BlockAmbient := ∀ s : I, Ambient (n s)

noncomputable def blockInsert (s : I) :
    Ambient (n s) →ₗ[ℂ] BlockAmbient n where
  toFun v := Pi.single s v
  map_add' v w := by
    classical
    funext t
    by_cases h : t = s
    · subst t; simp
    · simp [Pi.single_eq_of_ne h]
  map_smul' c v := by
    classical
    funext t
    by_cases h : t = s
    · subst t; simp
    · simp [Pi.single_eq_of_ne h]

noncomputable def blockProject (s : I) :
    BlockAmbient n →ₗ[ℂ] Ambient (n s) where
  toFun v := v s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem blockProject_insert_same (s : I) (v : Ambient (n s)) :
    blockProject n s (blockInsert n s v) = v := by
  simp [blockProject, blockInsert]

theorem blockProject_insert_other (s t : I) (h : t ≠ s)
    (v : Ambient (n s)) :
    blockProject n t (blockInsert n s v) = 0 := by
  simp [blockProject, blockInsert, Pi.single_eq_of_ne h]

variable {V : I → Type*} [∀ s, AddCommGroup (V s)] [∀ s, Module ℂ (V s)]

/-- Extend a source-target quotient variation by zero on every other block. -/
noncomputable def crossVariation (s t : I)
    (G : Ambient (n s) →ₗ[ℂ] V t) :
    BlockAmbient n →ₗ[ℂ] (∀ i, V i) where
  toFun v := Pi.single t (G (v s))
  map_add' v w := by
    funext i
    by_cases h : i = t
    · subst i; simp
    · simp [Pi.single_eq_of_ne h]
  map_smul' c v := by
    funext i
    by_cases h : i = t
    · subst i; simp
    · simp [Pi.single_eq_of_ne h]

theorem crossVariation_on_source (s t : I)
    (G : Ambient (n s) →ₗ[ℂ] V t) (v : Ambient (n s)) :
    crossVariation n s t G (blockInsert n s v) = Pi.single t (G v) := by
  simp [crossVariation, blockInsert]

theorem crossVariation_off_source (s t u : I) (h : s ≠ u)
    (G : Ambient (n s) →ₗ[ℂ] V t) (v : Ambient (n u)) :
    crossVariation n s t G (blockInsert n u v) = 0 := by
  simp [crossVariation, blockInsert, Pi.single_eq_of_ne h]

noncomputable def globalQuotient
    (F : ∀ s, Ambient (n s) →ₗ[ℂ] V s) :
    BlockAmbient n →ₗ[ℂ] (∀ s, V s) where
  toFun v s := F s (v s)
  map_add' v w := by funext s; simp
  map_smul' c v := by funext s; simp

theorem globalQuotient_surjective
    (F : ∀ s, Ambient (n s) →ₗ[ℂ] V s)
    (hF : ∀ s, Function.Surjective (F s)) :
    Function.Surjective (globalQuotient n F) := by
  intro v
  choose w hw using fun s => hF s (v s)
  exact ⟨w, funext hw⟩

#print axioms crossVariation_on_source
#print axioms crossVariation_off_source
#print axioms globalQuotient_surjective

end RectangularH3.ElevenCore
