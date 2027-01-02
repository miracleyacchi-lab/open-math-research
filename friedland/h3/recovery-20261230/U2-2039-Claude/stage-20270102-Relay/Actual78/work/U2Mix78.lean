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

variable [Fintype σ] [DecidableEq σ]
def combo {X:Type} [AddCommGroup X] [Module ℂ X] (f:σ → X) (t:σ → ℂ) :=
  ∑ r,t r • f r

theorem corner {X:Type} [AddCommGroup X] [Module ℂ X] (f:σ → X) (r:σ) :
    combo f (Pi.single r 1)=f r:=by
  simp [combo,Pi.single_apply]

def polynomial (f:σ → ℂ) : Poly σ := ∑ r,MvPolynomial.X r * MvPolynomial.C (f r)
omit [DecidableEq σ] in
theorem evaluate (f:σ → ℂ) (t:σ → ℂ) : MvPolynomial.eval t (polynomial f)=combo f t := by
  simp [polynomial,map_sum,combo]

theorem injective_open (F:σ → C m →ₗ[ℂ] C b)
    (r:σ) (inj:Function.Injective (F r)) : Often fun t=>Function.Injective ⇑(combo F t) := by
  let A:Fin m → Fin b → Poly σ:=fun j k=>polynomial fun i=>F i (Pi.single j 1) k
  have ev (t:σ → ℂ): evalRows A t=⇑(combo F t) ∘ (Pi.basisFun ℂ (Fin m)):=by
    funext j k
    simp only [evalRows,A,evaluate,combo,Function.comp_apply,Pi.basisFun_apply,
      LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply]
  have ok:finrank ℂ ↥(space A (Pi.single r 1))=Fintype.card (Fin m) := by
    rw [space,ev,corner]
    exact finrank_span_eq_card ((Pi.basisFun ℂ (Fin m)).linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr inj))
  refine (fix_dim A _ ok).mono ?_
  intro t ht
  rw [space,ev] at ht
  have li:=linearIndependent_iff_card_eq_finrank_span.mpr ht.symm
  have e:=linearIndependent_iff_injective_fintypeLinearCombination.mp li
  have eq:Fintype.linearCombination ℂ (⇑(combo F t) ∘ (Pi.basisFun ℂ (Fin m)))=combo F t:=by
    apply LinearMap.ext
    intro w
    simp only [Fintype.linearCombination_apply,Function.comp_apply,Pi.basisFun_apply]
    exact sumAxes _ _
  rw [eq] at e
  exact e

#print axioms corner
#print axioms injective_open
end Glue78
end
end RectangularH3.U2Jan.High77
