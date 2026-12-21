import X2ActualBasicTensor0203
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace RectangularH3.X2
open TensorProduct
variable {k V Z L : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup Z] [Module k Z]

/-- The normal donor input of X.2: when the original selected second
columns span the receiver's second space, their full third-column
spaces generate the *same* quotient by H₀. -/
theorem actual_normal_free_top_0203
    (y : L → V) (s : Finset L) (H₀ : Submodule k (V ⊗[k] Z))
    (hK : Submodule.span k (Set.range (fun l : s => y l)) = ⊤) :
    ((s.sup (fun l => (basicTensorColumn0203 (k:=k) (Z:=Z) (y l)).range)).map H₀.mkQ) = ⊤ := by
  rw [actual_basic_tensor_range_0203, TensorProduct.range_map_eq_span_tmul]
  have he : {t : V ⊗[k] Z | ∃ v : Submodule.span k (Set.range (fun l : s => y l)),
      ∃ z : Z, ((Submodule.span k (Set.range (fun l : s => y l))).subtype v) ⊗ₜ[k]
        (LinearMap.id : Z →ₗ[k] Z) z = t} = Set.range (fun p : V × Z => p.1 ⊗ₜ[k] p.2) := by
    ext t
    constructor
    · rintro ⟨v,z,rfl⟩
      exact ⟨(v,z),rfl⟩
    · rintro ⟨⟨v,z⟩,rfl⟩
      have hv : v ∈ Submodule.span k (Set.range (fun l : s => y l)) := by
        rw [hK]
        exact Submodule.mem_top
      exact ⟨⟨v,hv⟩,z,rfl⟩
  rw [he]
  have hspan : Submodule.span k (Set.range (fun p : V × Z => p.1 ⊗ₜ[k] p.2)) = ⊤ := by
    rw [← TensorProduct.span_tmul_eq_top (R:=k) (M:=V) (N:=Z)]
    congr 1
    ext t
    constructor
    · rintro ⟨⟨v,z⟩,rfl⟩
      exact ⟨v,z,rfl⟩
    · rintro ⟨v,z,rfl⟩
      exact ⟨(v,z),rfl⟩
  rw [hspan,Submodule.map_top,LinearMap.range_eq_top.mpr H₀.mkQ_surjective]

#print axioms actual_normal_free_top_0203
end RectangularH3.X2
