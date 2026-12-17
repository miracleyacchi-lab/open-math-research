import PaperRankSelectedPivot94
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Form the physical coordinate matrix of a genuine linear support
velocity map. Its rank is the dimension of that linear image. -/
namespace RectangularH3.Paper
open Matrix Module
open scoped Matrix BigOperators
variable {K R P J W : Type} [Field K] [Fintype J]
    [AddCommGroup W] [Module K W]

def flattenPivot94 : Matrix R P K ≃ₗ[K] ((R × P) → K) where
  toFun A x := A x.1 x.2
  invFun u := Matrix.of fun i j => u (i,j)
  left_inv _ := rfl
  right_inv _ := funext fun ⟨_,_⟩ => rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def chartVelocityMatrix94 (b : Basis J K W) (L : W →ₗ[K] Matrix R P K) :
    Matrix (R × P) J K := fun p j => L (b j) p.1 p.2

theorem chart_velocity_eval94 (b : Basis J K W) (L : W →ₗ[K] Matrix R P K)
    (v : J → K) :
    chartVelocityMatrix94 b L *ᵥ v = flattenPivot94 (L (∑ j, v j • b j)) := by
  funext p
  change ∑ j, L (b j) p.1 p.2 * v j =
    L (∑ j, v j • b j) p.1 p.2
  rw [map_sum]
  simp only [Matrix.sum_apply,map_smul,Matrix.smul_apply,smul_eq_mul,mul_comm]

theorem chart_velocity_rank94 (b : Basis J K W) (L : W →ₗ[K] Matrix R P K) :
    (chartVelocityMatrix94 b L).rank = finrank K (LinearMap.range L) := by
  let T := (flattenPivot94 (R:=R) (P:=P) (K:=K)).toLinearMap
  have hc : (chartVelocityMatrix94 b L).col = (T.comp L) ∘ b := rfl
  rw [Matrix.rank_eq_finrank_span_cols,hc,Set.range_comp,←Submodule.map_span,b.span_eq,
    Submodule.map_top,LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective T (flattenPivot94 (R:=R) (P:=P) (K:=K)).injective _).finrank_eq.symm

#print axioms chart_velocity_eval94
#print axioms chart_velocity_rank94
end RectangularH3.Paper
