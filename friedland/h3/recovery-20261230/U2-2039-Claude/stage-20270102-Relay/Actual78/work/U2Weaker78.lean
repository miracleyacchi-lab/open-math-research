import U2Joined78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 3100000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

namespace Glue78
open Assembly Global78 Open78
open Compact (B)
variable {U:Fin a → Submodule ℂ (C b)} (D:Assembly T a b z U)
variable (u:Idx T a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ)
    (E:Nets T a b c n z) (W:D.Bases)
    (F:Family78 T a b) {σ:Type}

namespace Relax

def Legal :=
  ∀ j:Fin a, (∀w,F j w∈U j) ∧ (∀w∈(D.f j).W,F j w∈U j ⊓ U (next59 j)) ∧
    (∀w∈(D.f j).E,F j (diagonal (weight (D.S j).s (D.S j).y) w)∈U (B j))

theorem legal_original : Legal D (original D):=by
  intro j
  refine ⟨(original_ok D j).1,(original_ok D j).2.1,?_⟩
  intro w hw
  have h:=((D.f j).kernel w ((D.sizes j).1 hw)).mpr hw
  change (U (B j)).mkQ _=0 at h
  rw [←LinearMap.mem_ker,Submodule.ker_mkQ] at h
  exact h

theorem legal_blend [Fintype σ] (L:σ → Family78 T a b) (h:∀i,Legal D (L i)) (x:σ → ℂ) :
    Legal D (blend L x):=by
  intro j
  refine ⟨fun w=>?_,fun w hw=>?_,fun w hw=>?_⟩ <;> rw [blend_value]
  · exact (U j).sum_mem fun r _=>(U j).smul_mem _ ((h r j).1 w)
  · exact (U j ⊓ U (next59 j)).sum_mem fun r _=>
      (U j ⊓ U (next59 j)).smul_mem _ ((h r j).2.1 w hw)
  exact (U (B j)).sum_mem fun r _=>(U (B j)).smul_mem _ ((h r j).2.2 w hw)

theorem thin_kernel {m:ℕ} {X:Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (P:Submodule ℂ (C m)) (f g:C m →ₗ[ℂ] X) (lt:finrank ℂ ↥(P.map f) ≤ finrank ℂ ↥(P.map g))
    (sub:∀w∈P,f w=0→g w=0) :
    finrank ℂ ↥(P.map g)=finrank ℂ ↥(P.map f) ∧ ∀w∈P,g w=0 ↔ f w=0 := by
  let l:=f.domRestrict P
  let r:=g.domRestrict P
  have s:l.ker≤r.ker:=by
    intro w hw
    exact LinearMap.mem_ker.mpr (sub w w.property (LinearMap.mem_ker.mp hw))
  have h:=l.finrank_range_add_finrank_ker
  have k:=r.finrank_range_add_finrank_ker
  have le:=Submodule.finrank_mono s
  rw [←LinearMap.range_domRestrict,←LinearMap.range_domRestrict] at lt
  change finrank ℂ ↥l.range≤finrank ℂ ↥r.range at lt
  have ke:l.ker=r.ker:=Submodule.eq_of_le_of_finrank_eq s (by omega)
  refine ⟨?_,?_⟩
  · rw [←LinearMap.range_domRestrict,←LinearMap.range_domRestrict]
    change finrank ℂ ↥r.range=finrank ℂ ↥l.range
    omega
  intro w hw
  change r ⟨w,hw⟩=0 ↔ l ⟨w,hw⟩=0
  rw [←LinearMap.mem_ker,←LinearMap.mem_ker,ke]

#print axioms thin_kernel
#print axioms legal_blend
end Relax
end Glue78
end
end RectangularH3.U2Jan.High77
