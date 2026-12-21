import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.TensorProduct.Finite

/-! V24 X.2: the exceptional contribution is measured in the quotient
by the actual H₀ (78). This bound does not replace H₀ by another subspace
with the same dimension. -/
namespace RectangularH3.X2

open TensorProduct LinearMap
variable {k V Z : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup Z] [Module k Z] [FiniteDimensional k V] [FiniteDimensional k Z]

theorem exceptional_tensor_rank_0134
    (B' : Submodule k V) (H₀ : Submodule k (V ⊗[k] Z)) (K ell Bj δ p : ℕ)
    (hZ : Module.finrank k Z = ell)
    (hB : Module.finrank k B' + Bj = K)
    (hH : Module.finrank k H₀ + δ = K * ell)
    (hcap : p + Bj * ell ≤ δ) :
    p ≤ Module.finrank k (LinearMap.range
      (H₀.mkQ.comp (TensorProduct.map B'.subtype (LinearMap.id : Z →ₗ[k] Z)))) := by
  classical
  let i : (B' ⊗[k] Z) →ₗ[k] V ⊗[k] Z := TensorProduct.map B'.subtype LinearMap.id
  obtain ⟨r,hr⟩ := B'.subtype.exists_leftInverse_of_injective B'.ker_subtype
  have hi : Function.Injective i := by
    have hh : (TensorProduct.map r (LinearMap.id : Z →ₗ[k] Z)).comp i = LinearMap.id := by
      dsimp only [i]
      rw [← TensorProduct.map_comp, hr, LinearMap.id_comp, TensorProduct.map_id]
    apply Function.LeftInverse.injective (g := TensorProduct.map r (LinearMap.id : Z →ₗ[k] Z))
    intro x
    exact LinearMap.congr_fun hh x
  let f := H₀.mkQ.comp i
  have hker : LinearMap.ker f ≤ H₀.comap i := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  let kMap : LinearMap.ker f →ₗ[k] H₀ :=
    (i.comp (LinearMap.ker f).subtype).codRestrict H₀ (fun x => hker x.2)
  have hk : Module.finrank k (LinearMap.ker f) ≤ Module.finrank k H₀ := by
    apply LinearMap.finrank_le_finrank_of_injective (f := kMap)
    intro x y h
    apply Subtype.ext
    exact hi (congrArg Subtype.val h)
  have hd := f.finrank_range_add_finrank_ker
  rw [Module.finrank_tensorProduct, hZ] at hd
  have he := congrArg (fun n : ℕ => n * ell) hB
  rw [Nat.add_mul] at he
  change p ≤ Module.finrank k (LinearMap.range f)
  omega

#print axioms exceptional_tensor_rank_0134
end RectangularH3.X2
