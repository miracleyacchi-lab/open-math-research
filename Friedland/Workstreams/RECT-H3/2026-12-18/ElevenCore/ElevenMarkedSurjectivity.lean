import ElevenGlobalCovectorZero

namespace RectangularH3.ElevenCore

/-- Every linear map from a finite coordinate space into a quotient
admits a linear lift, by lifting its values on the coordinate basis. -/
theorem coordinate_quotient_lift {m : ℕ} {V W : Type*}
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (q : V →ₗ[ℂ] W) (hq : Function.Surjective q)
    (f : (Fin m → ℂ) →ₗ[ℂ] W) :
    ∃ g : (Fin m → ℂ) →ₗ[ℂ] V, q.comp g = f := by
  classical
  let b := Pi.basisFun ℂ (Fin m)
  choose v hv using fun i => hq (f (b i))
  let g := b.constr ℂ v
  refine ⟨g, ?_⟩
  apply b.ext
  intro i
  simp [g, hv]

/-- The marked output must have the quotient as its codomain, not the
whole ambient space of an endomorphism projection. -/
noncomputable def quotientMarkedMap {m : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (S : Fin 6 → Submodule ℂ V)
    (G : Ambient m →ₗ[ℂ] V) :
    ∀ i : Fin 6, (Fin m → ℂ) →ₗ[ℂ] (V ⧸ S i) :=
  fun i => (S i).mkQ.comp (G.comp (rowEmbedding m i))

noncomputable def ambientRow {m : ℕ} (i : Fin 6) :
    Ambient m →ₗ[ℂ] (Fin m → ℂ) where
  toFun z v := z (⟨i.val,by omega⟩,v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ambientRow_embedding {m : ℕ} (i j : Fin 6) (v : Fin m → ℂ) :
    ambientRow i (rowEmbedding m j v) = if i = j then v else 0 := by
  classical
  funext w
  by_cases he : i = j
  · subst j
    simp [ambientRow, rowEmbedding, pureCoordinates]
  · have hn : (⟨i.val,by omega⟩ : Fin 8) ≠ ⟨j.val,by omega⟩ := by
      intro h
      exact he (Fin.ext (congrArg Fin.val h))
    simp [ambientRow, rowEmbedding, pureCoordinates, Pi.single_apply, he, hn]

theorem quotientMarkedMap_surjective {m : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (S : Fin 6 → Submodule ℂ V) :
    Function.Surjective (quotientMarkedMap (m := m) S) := by
  classical
  intro f
  choose g hg using fun i =>
    coordinate_quotient_lift (S i).mkQ (S i).mkQ_surjective (f i)
  refine ⟨∑ i, (g i).comp (ambientRow i), ?_⟩
  funext i
  ext v
  have he : (∑ j : Fin 6, (g j).comp (ambientRow j))
      (rowEmbedding m i v) = g i v := by
    simp [LinearMap.sum_apply, ambientRow_embedding, apply_ite,
      Finset.sum_ite_eq']
  change (S i).mkQ ((∑ j : Fin 6, (g j).comp (ambientRow j))
      (rowEmbedding m i v)) = f i v
  rw [he]
  exact LinearMap.congr_fun (hg i) v

#print axioms quotientMarkedMap_surjective

end RectangularH3.ElevenCore
