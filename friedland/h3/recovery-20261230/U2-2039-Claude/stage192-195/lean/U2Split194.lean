import U2Split192
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7200000
set_option maxRecDepth 45000
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] {a b c:Nat}
open MvPolynomial
variable {Λ:Type*} [DecidableEq Λ] {K m:ℕ}

theorem enough194 (U:Submodule ℂ (Λ→ℂ)) (ψ:(Λ→ℂ)→ₗ[ℂ](Fin K→ℂ))
    (e:Fin m ↪ Λ)
    (t:∀i,Pi.single (e i) (1:ℂ)∈U)
    (z:∀i,ψ (Pi.single (e i) 1)=0):
    Enough192 U ψ m:=by
  refine ⟨read190 e,fun v=>⟨∑i,v i • (Pi.single (e i) 1:Λ→ℂ),
    Submodule.sum_mem _ (fun i _=>Submodule.smul_mem _ _ (t i)),?_,?_⟩⟩
  · simp only [map_sum,map_smul,z,smul_zero,sum_const_zero]
  funext j
  change (∑i,v i • (Pi.single (e i) 1:Λ→ℂ)) (e j)=v j
  simp [Finset.sum_apply,Pi.single_apply,e.injective.eq_iff,mul_ite]

def expand194 [Fintype Λ] (Y:Λ→Fin K→ℂ):(Λ→ℂ)→ₗ[ℂ](Fin K→ℂ) where
  toFun:=fun v=>∑i,v i • Y i
  map_add':=by intros;simp [add_smul,sum_add_distrib]
  map_smul':=by intros;simp [Finset.smul_sum,smul_smul]

theorem expand194_single [Fintype Λ] (Y:Λ→Fin K→ℂ) (i:Λ):
    expand194 Y (Pi.single i 1)=Y i:=by
  change (∑j,(Pi.single i 1:Λ→ℂ) j • Y j)=_
  simp [Pi.single_apply,ite_smul]

#print axioms enough194
end
end RectangularH3.U2Jan
