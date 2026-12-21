import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Map

/-! V24 (78). The j-bank positions really are pure tensors with
independent third labels. Read each stripe by an actual third-axis
functional, then use the physical quotient that deletes these stripes
to attach the i-bank. -/
namespace RectangularH3.X2

open TensorProduct
variable {k V Z : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup Z] [Module k Z]

private theorem coeffs_of_independent_0134 {ι M : Type*}
    [AddCommGroup M] [Module k M] {v : ι → M} (hv : LinearIndependent k v) :
    ∃ l : ι → M →ₗ[k] k, (∀ i, l i (v i) = 1) ∧ Pairwise (fun i j => l i (v j) = 0) := by
  classical
  obtain ⟨r, hr⟩ := (Finsupp.linearCombination k v).exists_leftInverse_of_injective
    (linearIndependent_iff_ker.mp hv)
  let l : ι → M →ₗ[k] k := fun i => (Finsupp.lapply i).comp r
  have he (j : ι) : r (v j) = Finsupp.single j 1 := by
    simpa using LinearMap.congr_fun hr (Finsupp.single j (1:k))
  refine ⟨l, ?_, ?_⟩
  · intro i
    change r (v i) i = 1
    simp [he]
  · intro i j hne
    change r (v j) i = 0
    simp [he, hne]

theorem independent_labeled_stripes_0134 {J : Type*} {L : J → Type*}
    (z : J → Z) (y : ∀ j, L j → V)
    (hz : LinearIndependent k z) (hy : ∀ j, LinearIndependent k (y j)) :
    LinearIndependent k (fun w : Sigma L => y w.1 w.2 ⊗ₜ[k] z w.1) := by
  classical
  obtain ⟨l,hl₁,hl₀⟩ := coeffs_of_independent_0134 hz
  choose r hr₁ hr₀ using fun j => coeffs_of_independent_0134 (hy j)
  let Q (w : Sigma L) : (V ⊗[k] Z) →ₗ[k] k :=
    (TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map (r w.1 w.2) (l w.1))
  have hEval (u w : Sigma L) : Q u (y w.1 w.2 ⊗ₜ[k] z w.1) =
      r u.1 u.2 (y w.1 w.2) * l u.1 (z w.1) := by
    simp [Q,smul_eq_mul]
  refine LinearIndependent.of_pairwise_dual_eq_zero_one _ Q ?_ ?_
  · rintro ⟨i,u⟩ ⟨j,v⟩ h
    rw [hEval]
    by_cases hji : i=j
    · subst j
      have huv : u ≠ v := fun he => h (by simp [he])
      change r i u (y i v) * l i (z i) = 0
      rw [hr₀ i huv,zero_mul]
    · rw [hl₀ hji,mul_zero]
  · rintro ⟨i,u⟩
    rw [hEval]
    change r i u (y i u) * l i (z i) = 1
    rw [hr₁,hl₁,one_mul]

theorem leading_and_secondary_core_independent_0134 {J I : Type*} {L : J → Type*}
    (z : J → Z) (y : ∀ j, L j → V) (v : I → V ⊗[k] Z)
    (T : Submodule k (V ⊗[k] Z))
    (hz : LinearIndependent k z) (hy : ∀ j, LinearIndependent k (y j))
    (hfoot : ∀ j u, y j u ⊗ₜ[k] z j ∈ T)
    (hv : LinearIndependent k (T.mkQ ∘ v)) :
    LinearIndependent k (Sum.elim (fun w : Sigma L => y w.1 w.2 ⊗ₜ[k] z w.1) v) := by
  let s : Sigma L → T := fun w => ⟨y w.1 w.2 ⊗ₜ[k] z w.1,hfoot _ _⟩
  have hs : LinearIndependent k s :=
    (independent_labeled_stripes_0134 z y hz hy).of_comp T.subtype
  exact hs.sumElim_of_quotient v hv

#print axioms independent_labeled_stripes_0134
#print axioms leading_and_secondary_core_independent_0134
end RectangularH3.X2
