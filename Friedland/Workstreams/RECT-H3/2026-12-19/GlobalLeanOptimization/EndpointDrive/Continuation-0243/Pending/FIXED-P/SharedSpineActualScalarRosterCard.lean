import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Complex.Basic
import SharedSpinePhysicalScalarCore
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace RectangularH3.SharedSpine
open Module TensorProduct LinearMap

theorem actual_scalar_core_roster_card {I J D : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [Fintype D]
    {a b b₀ k r : ℕ} (ha : Fintype.card (Option I) = a) (hb : b = b₀ + k)
    (hr : r + (b + Fintype.card D) = a*b)
    (F : I → (Fin b₀ → ℂ) →ₗ[ℂ] ((Fin b₀ → ℂ) × (D → ℂ)))
    (x : J → Option I → ℂ) (y : J → Fin b₀ → ℂ)
    (hO : Function.Surjective (scalarTangentPreRaw (LinearMap.inl ℂ _ _) F))
    (hI : LinearIndependent ℂ (fun j => x j ⊗ₜ[ℂ] y j))
    (hK : Submodule.span ℂ (Set.range (fun j => x j ⊗ₜ[ℂ] y j)) =
      (scalarTangentPreRaw (LinearMap.inl ℂ _ _) F).ker) :
    Nonempty (Fin r ≃ J ⊕ I × Fin k) := by
  classical
  let P := scalarTangentPreRaw (LinearMap.inl ℂ _ _) F
  let _ : FiniteDimensional ℂ ((Option I → ℂ) ⊗[ℂ] (Fin b₀ → ℂ)) :=
    Module.Finite.of_basis ((Pi.basisFun ℂ (Option I)).tensorProduct (Pi.basisFun ℂ (Fin b₀)))
  have hc := P.finrank_range_add_finrank_ker
  have htop : P.range = ⊤ := LinearMap.range_eq_top.mpr hO
  have hJ : finrank ℂ P.ker = Fintype.card J := by rw [← hK]; exact finrank_span_eq_card hI
  rw [htop,finrank_top,Module.finrank_prod,Module.finrank_tensorProduct,
    Module.finrank_fin_fun,Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card,ha,hJ] at hc
  have hcI : Fintype.card I + 1 = a := by simpa [Fintype.card_option] using ha
  have hmul : Fintype.card I * k + k = a*k := by
    rw [← hcI,Nat.add_mul,one_mul]
  have heq : Fintype.card (J ⊕ I × Fin k) = r := by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    rw [hb,Nat.mul_add] at hr
    omega
  exact ⟨(Fintype.equivFinOfCardEq heq).symm⟩

#print axioms actual_scalar_core_roster_card
end RectangularH3.SharedSpine
