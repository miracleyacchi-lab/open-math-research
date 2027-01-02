import U2Select78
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

open Matrix Interpolate MvPolynomial
variable {I J:Type} (P:Chart I J b k) (A:Matrix I (Fin b) (Poly σ))

def ray (w:Fin b → Poly σ) : Fin k → Poly σ :=
  (P.pivot A).det • (w ∘ P.back) - (w ∘ P.front) ᵥ* ((P.pivot A).adjugate * P.remCols A)

theorem eval_ray (x:σ → ℂ) (w:Fin b → Poly σ) (j:Fin k) :
    eval x (ray P A w j) = P.projection (val x A) (fun l=>eval x (w l)) j := by
  have ad:val x (P.pivot A).adjugate=(P.pivot (val x A)).adjugate :=
    RingHom.map_adjugate _ _
  have e:val x ((P.pivot A).adjugate * P.remCols A)=
      (P.pivot (val x A)).adjugate * P.remCols (val x A) := by rw [v_mul,ad];rfl
  change _=((P.pivot (val x A)).det • ((fun l=>eval x (w l)) ∘ P.back) -
    ((fun l=>eval x (w l)) ∘ P.front) ᵥ* ((P.pivot (val x A)).adjugate * P.remCols (val x A))) j
  rw [←e]
  simp only [ray,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul,P.ev_pivot,
    Function.comp_apply,vecMul,dotProduct,map_sum,val,Matrix.map_apply]

#print axioms eval_ray
end Glue78
end
end RectangularH3.U2Jan.High77
