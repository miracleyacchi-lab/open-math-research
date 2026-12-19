import ElevenConcreteRankOpen

namespace RectangularH3.ElevenCore
open scoped BigOperators Topology

theorem matrix_right_inverse_of_surjective {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ)
    (h : Function.Surjective A.mulVec) :
    ∃ R : Matrix (Fin n) (Fin m) ℂ, A * R = 1 := by
  classical
  choose v hv using fun j : Fin m => h (Pi.single j 1)
  refine ⟨fun i j => v j i, ?_⟩
  ext i j
  have he := congrFun (hv j) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.one_apply, Pi.single_apply, eq_comm] using he

theorem matrix_left_inverse_of_injective {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ)
    (h : Function.Injective A.mulVec) :
    ∃ R : Matrix (Fin n) (Fin m) ℂ, R * A = 1 := by
  classical
  let f := A.mulVecLin
  have hf : Function.Injective f := h
  let e := LinearEquiv.ofInjective f hf
  obtain ⟨T,hT⟩ := Submodule.exists_isCompl f.range
  let g := e.symm.toLinearMap.comp
    (Submodule.linearProjOfIsCompl f.range T hT)
  have hg : ∀ z, g (f z) = z := by
    intro z
    change e.symm (Submodule.linearProjOfIsCompl f.range T hT
      ((e z : f.range) : Fin m → ℂ)) = z
    simp
  let R : Matrix (Fin n) (Fin m) ℂ := fun i j => g (Pi.single j 1) i
  refine ⟨R,?_⟩
  ext i j
  have hv : f (Pi.single j 1) = fun k => A k j := by
    ext k
    simp [f, Matrix.mulVecLin, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hs : (fun k => A k j) = ∑ k : Fin m, A k j • Pi.single k (1 : ℂ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have he := congrFun (hg (Pi.single j 1)) i
  rw [hv,hs,map_sum] at he
  simpa [R,Matrix.mul_apply,Finset.sum_apply,Pi.single_apply,mul_comm] using he

theorem matrix_rank_open_at_surjective
    {U : Type*} [TopologicalSpace U] {m n : ℕ}
    (u : U) (A : U → Matrix (Fin m) (Fin n) ℂ)
    (hc : Continuous A) (h : Function.Surjective (A u).mulVec) :
    {v | Function.Surjective (A v).mulVec} ∈ 𝓝 u := by
  obtain ⟨R,hR⟩ := matrix_right_inverse_of_surjective (A u) h
  exact matrix_surjective_neighborhood u A R hc hR

theorem matrix_rank_open_at_injective
    {U : Type*} [TopologicalSpace U] {m n : ℕ}
    (u : U) (A : U → Matrix (Fin m) (Fin n) ℂ)
    (hc : Continuous A) (h : Function.Injective (A u).mulVec) :
    {v | Function.Injective (A v).mulVec} ∈ 𝓝 u := by
  obtain ⟨R,hR⟩ := matrix_left_inverse_of_injective (A u) h
  exact matrix_injective_neighborhood u A R hc hR

#print axioms matrix_rank_open_at_surjective
#print axioms matrix_rank_open_at_injective
end RectangularH3.ElevenCore
