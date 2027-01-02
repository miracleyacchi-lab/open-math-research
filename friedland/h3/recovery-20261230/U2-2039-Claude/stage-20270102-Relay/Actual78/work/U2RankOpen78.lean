import U2Joined78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2400000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

namespace Glue78
open Compact (B)
variable {m k d:ℕ} {U V H:Submodule ℂ (C b)} {W:Submodule ℂ (C m)}
  {φ ψ:C m →ₗ[ℂ] C b} {Q R:C b →ₗ[ℂ] C k} {σ:Type}

variable [Fintype σ] [DecidableEq σ]
theorem rank_open (L:σ → C m →ₗ[ℂ] C b) (r:σ) (H:Submodule ℂ (C b))
    (P:Submodule ℂ (C m)) :
    Often fun x=>rankAt H (P.map (L r))≤rankAt H (P.map (combo L x)) := by
  let e:=(Module.finBasis ℂ (C b ⧸ H)).equivFun
  let f:=Module.finBasis ℂ ↥P
  let A:=fun j k=>polynomial fun l=>e (H.mkQ (L l (f j))) k
  have dim (x:σ → ℂ):finrank ℂ ↥(space A x)=rankAt H (P.map (combo L x)) := by
    have ev:evalRows A x=⇑e.toLinearMap ∘ H.mkQ ∘ ⇑(combo L x) ∘ P.subtype ∘ f:=by
      funext j k
      simp only [evalRows,A,evaluate,combo,Function.comp_apply,LinearMap.sum_apply,LinearMap.smul_apply,
        map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,Submodule.subtype_apply]
      rfl
    have span_eq:space A x=(((P.map (combo L x)).map H.mkQ).map e.toLinearMap) := by
      rw [space,ev,Set.range_comp,Set.range_comp,Set.range_comp,Set.range_comp,
          ←Submodule.map_span,←Submodule.map_span,←Submodule.map_span,←Submodule.map_span,
          f.span_eq,Submodule.map_subtype_top]
    rw [span_eq]
    exact e.finrank_map_eq _
  refine (lower A (Pi.single r 1)).mono ?_
  intro x hx
  rw [dim,dim,corner] at hx
  exact hx

#print axioms rank_open
end Glue78
end
end RectangularH3.U2Jan.High77
