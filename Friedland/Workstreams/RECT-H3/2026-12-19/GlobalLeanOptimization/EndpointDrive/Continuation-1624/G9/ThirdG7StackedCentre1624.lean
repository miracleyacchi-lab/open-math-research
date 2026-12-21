import ThirdG7CentreLift1353
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Lean.Elab.Tactic.Omega

namespace RectangularH3.ThirdG9
open Matrix Module
variable {K I P Q : Type*} [Field K] [Fintype I] [Fintype P] [DecidableEq P]

/-- Both sets of residual constraints are independent: for any actual
annihilator values, adjust the old centre pivot coordinates by adding a
combination of the original centre columns. -/
theorem g7_literal_stacked_surjective (M : Matrix Q I K) (U : Matrix I P K)
    (r : P → I) (hp : (U.submatrix r id).det ≠ 0) (hMU : M * U = 0)
    (hM : Function.Surjective M.mulVec) :
    Function.Surjective (fun x : I → K => (x ∘ r, M *ᵥ x)) := by
  rintro ⟨a,b⟩
  obtain ⟨x,hx⟩ := hM b
  let w : P → K := (U.submatrix r id)⁻¹ *ᵥ (a - x ∘ r)
  have he : (U *ᵥ w) ∘ r = a - x ∘ r := by
    change (U.submatrix r id) *ᵥ
      ((U.submatrix r id)⁻¹ *ᵥ (a - x ∘ r)) = a - x ∘ r
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp),
      Matrix.one_mulVec]
  refine ⟨x + U *ᵥ w, Prod.ext ?_ ?_⟩
  · change (x + U *ᵥ w) ∘ r = a
    funext p
    change x (r p) + (U *ᵥ w) (r p) = a p
    have heP : (U *ᵥ w) (r p) = a p - x (r p) := congrFun he p
    rw [heP]
    change x (r p) + (a p - x (r p)) = a p
    rw [add_comm, sub_add_cancel]
  · change M *ᵥ (x + U *ᵥ w) = b
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hMU, Matrix.zero_mulVec, add_zero, hx]

def g7LiteralStacked (M : Matrix Q I K) (r : P → I) :
    (I → K) →ₗ[K] ((P → K) × (Q → K)) where
  toFun x := (x ∘ r, M *ᵥ x)
  map_add' x y := by
    rw [Matrix.mulVec_add]
    rfl
  map_smul' a x := by
    rw [Matrix.mulVec_smul]
    rfl

/-- At the actual pair of earlier-centre pivots, the free residual
dimension is the ambient effective rank less the two ordinary span ranks. -/
theorem g7_literal_stacked_kernel_finrank [Fintype Q]
    (M : Matrix Q I K) (U : Matrix I P K) (r : P → I)
    (hp : (U.submatrix r id).det ≠ 0) (hMU : M * U = 0)
    (hM : Function.Surjective M.mulVec) :
    finrank K (g7LiteralStacked M r).ker =
      Fintype.card I - Fintype.card P - Fintype.card Q := by
  have hs : Function.Surjective (g7LiteralStacked M r) :=
    g7_literal_stacked_surjective M U r hp hMU hM
  have hd := LinearMap.finrank_range_add_finrank_ker (g7LiteralStacked M r)
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_prod,
    Module.finrank_pi, Module.finrank_pi, Module.finrank_pi] at hd
  omega

#print axioms g7_literal_stacked_surjective
#print axioms g7_literal_stacked_kernel_finrank
end RectangularH3.ThirdG9
