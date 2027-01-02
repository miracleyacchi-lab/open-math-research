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

def Allowed (U V H:Submodule ℂ (C b)) (W:Submodule ℂ (C m))
    (φ ψ:C m →ₗ[ℂ] C b) :=
  (∀ x,ψ x∈U) ∧ (∀ x∈W, ψ x∈U ⊓ V) ∧ (∀ x,φ x∈H → ψ x∈H)

structure Exact (U V H:Submodule ℂ (C b)) (W:Submodule ℂ (C m))
    (φ ψ:C m →ₗ[ℂ] C b) : Prop where
  inj:Function.Injective ψ
  ran:ψ.range=U
  meet:W.map ψ=U ⊓ V
  kill:∀w,H.mkQ (ψ w)=0 ↔ H.mkQ (φ w)=0

theorem exact_map (a:Allowed U V H W φ ψ) (inj:Function.Injective φ) (inj':Function.Injective ψ)
    (ran:φ.range=U) (meet:W.map φ=U ⊓ V) : Exact U V H W φ ψ := by
  have eq:ψ.range=U:=by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x,rfl⟩
      exact a.1 x
    rw [←ran,LinearMap.finrank_range_of_inj inj,LinearMap.finrank_range_of_inj inj']
  refine ⟨inj',eq,?_,?_⟩
  · apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x,hx,rfl⟩
      exact a.2.1 x hx
    rw [←meet,←LinearMap.range_domRestrict,←LinearMap.range_domRestrict]
    exact (LinearMap.finrank_range_of_inj (f:=ψ.domRestrict W) (inj'.comp W.injective_subtype)).trans
      (LinearMap.finrank_range_of_inj (f:=φ.domRestrict W) (inj.comp W.injective_subtype)).symm
  have ke:(H.mkQ.comp φ).ker=(H.mkQ.comp ψ).ker := by
    apply Submodule.eq_of_le_of_finrank_eq
    · intro x hx
      rw [LinearMap.mem_ker,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ] at hx ⊢
      exact a.2.2 x hx
    have f:=(H.mkQ.comp φ).finrank_range_add_finrank_ker
    have g:=(H.mkQ.comp ψ).finrank_range_add_finrank_ker
    rw [LinearMap.range_comp,ran] at f
    rw [LinearMap.range_comp,eq] at g
    exact Nat.add_left_cancel (f.trans g.symm)
  intro w
  change (H.mkQ.comp ψ) w=0 ↔ (H.mkQ.comp φ) w=0
  rw [←LinearMap.mem_ker,←LinearMap.mem_ker,ke]

theorem Exact.rank (r:Exact U V H W φ ψ) (P:Submodule ℂ (C m)) :
    rankAt H (P.map ψ)=rankAt H (P.map φ) := by
  let F:=(H.mkQ.comp ψ).domRestrict P
  let G:=(H.mkQ.comp φ).domRestrict P
  have ke:F.ker=G.ker:=by
    ext w
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    exact r.kill _
  have hf:=F.finrank_range_add_finrank_ker
  have hg:=G.finrank_range_add_finrank_ker
  rw [ke] at hf
  have eq:=Nat.add_right_cancel (hf.trans hg.symm)
  have aux (f:C m →ₗ[ℂ] C b) :
      ((H.mkQ.comp f).domRestrict P).range=(P.map f).map H.mkQ:=
    (LinearMap.range_domRestrict _ _).trans (Submodule.map_comp f H.mkQ P)
  unfold F G at eq
  rw [aux,aux] at eq
  exact eq

theorem Exact.size (r:Exact U V H W φ ψ) (s:C m) (x:ℂ) :
    finrank ℂ ↥(W.map (project54 H ψ s x))=finrank ℂ ↥(W.map (project54 H φ s x)) :=
  (projected_dim H ψ s x W).trans ((r.rank _).trans (projected_dim H φ s x W).symm)


#print axioms exact_map
#print axioms Exact.rank
#print axioms Exact.size
end Glue78
end
end RectangularH3.U2Jan.High77
