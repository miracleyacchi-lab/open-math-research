import ElevenQuotientDimensions

namespace RectangularH3.ElevenCore
open scoped BigOperators

noncomputable def radialFamily {I : Type*} (x : ProductVariable I → ℂ)
    (s : I) (n h : ℕ) : Fin (8*n-h) → Ambient n :=
  fun j => pureCoordinates (fun u => coordX x s j.val u.val)
    (fun v => coordY x s j.val v.val)

noncomputable def augmentedFamily {I : Type*} (x : ProductVariable I → ℂ)
    (s : I) (n h : ℕ) (i : Fin 6) :
    (Fin (8*n-h) ⊕ Fin n) → Ambient n :=
  Sum.elim (radialFamily x s n h)
    (fun j => rowEmbedding n i (Pi.single j 1))

theorem augmented_entry {I : Type*} (x : ProductVariable I → ℂ)
    (s : I) (n h : ℕ) (i : Fin 6)
    (j : Fin (8*n-h) ⊕ Fin n) (p : Fin 8 × Fin n) :
    augmentedFamily x s n h i j p =
      MvPolynomial.eval x (parametricRadial s n h ⟨i.val,by omega⟩ j p) := by
  classical
  rcases p with ⟨u,v⟩
  cases j with
  | inl j => simp [augmentedFamily, radialFamily, pureCoordinates,
      coordX, coordY, parametricRadial]
  | inr j =>
    by_cases hu : u = (⟨i.val,by omega⟩ : Fin 8) <;>
      by_cases hv : v = j <;>
      simp [augmentedFamily, rowEmbedding, pureCoordinates, parametricRadial,
        Pi.single_apply, hu, hv]

theorem augmented_independent_of_kernel {I : Type*}
    (x : ProductVariable I → ℂ) (s : I) (n h : ℕ) (i : Fin 6)
    (hk : ∀ z : (Fin (8*n-h) ⊕ Fin n) → ℂ,
      ((parametricRadial s n h ⟨i.val,by omega⟩).map
        (MvPolynomial.eval x)).transpose.mulVec z = 0 → z = 0) :
    LinearIndependent ℂ (augmentedFamily x s n h i) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro z hz
  have hm : ((parametricRadial s n h ⟨i.val,by omega⟩).map
      (MvPolynomial.eval x)).transpose.mulVec z = 0 := by
    funext p
    have hp := congrFun hz p
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      augmented_entry, mul_comm] using hp
  intro j
  exact congrFun (hk z hm) j

theorem radial_independent_of_augmented {I : Type*}
    (x : ProductVariable I → ℂ) (s : I) (n h : ℕ) (i : Fin 6)
    (hi : LinearIndependent ℂ (augmentedFamily x s n h i)) :
    LinearIndependent ℂ (radialFamily x s n h) := by
  exact hi.comp Sum.inl Sum.inl_injective

#print axioms augmented_independent_of_kernel
#print axioms radial_independent_of_augmented

end RectangularH3.ElevenCore
