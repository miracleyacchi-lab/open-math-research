import PaperChartVelocityMatrix94

/-! Form the physical coordinate matrix of a genuine linear support
velocity map. Its rank is the dimension of that linear image. -/
namespace RectangularH3.Paper
open Matrix Module
open scoped Matrix BigOperators
variable {K R P J W : Type} [Field K] [Fintype J]
    [AddCommMonoid W] [Module K W]

noncomputable def chartVelocityMatrix95 (b : Basis J K W) (L : W →ₗ[K] Matrix R P K) :
    Matrix (R × P) J K := fun p j => L (b j) p.1 p.2

theorem chart_velocity_eval95 (b : Basis J K W) (L : W →ₗ[K] Matrix R P K)
    (v : J → K) :
    chartVelocityMatrix95 b L *ᵥ v = flattenPivot94 (L (∑ j, v j • b j)) := by
  funext p
  change ∑ j, L (b j) p.1 p.2 * v j =
    L (∑ j, v j • b j) p.1 p.2
  rw [map_sum]
  simp only [Matrix.sum_apply,map_smul,Matrix.smul_apply,smul_eq_mul,mul_comm]

theorem chart_velocity_rank95 (b : Basis J K W) (L : W →ₗ[K] Matrix R P K) :
    (chartVelocityMatrix95 b L).rank = finrank K (LinearMap.range L) := by
  let T := (flattenPivot94 (R:=R) (P:=P) (K:=K)).toLinearMap
  have hc : (chartVelocityMatrix95 b L).col = (T.comp L) ∘ b := rfl
  rw [Matrix.rank_eq_finrank_span_cols,hc,Set.range_comp,←Submodule.map_span,b.span_eq,
    Submodule.map_top,LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective T (flattenPivot94 (R:=R) (P:=P) (K:=K)).injective _).finrank_eq.symm

#print axioms chart_velocity_eval95
#print axioms chart_velocity_rank95
end RectangularH3.Paper
