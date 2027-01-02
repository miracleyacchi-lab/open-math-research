import U2Stabilizer78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2600000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open Compact (B)
variable {m k:ℕ} {U V H:Submodule ℂ (C b)} {W:Submodule ℂ (C m)}
   {φ ψ:C m →ₗ[ℂ] C b} {Q:C b →ₗ[ℂ] C k} {g:C k ≃ₗ[ℂ] C k}

structure Adjusted (U V H:Submodule ℂ (C b)) (W:Submodule ℂ (C m))
    (φ ψ:C m →ₗ[ℂ] C b) (Q:C b →ₗ[ℂ] C k) (g:C k ≃ₗ[ℂ] C k) : Prop where
  inj : Function.Injective ψ
  ran : ψ.range=U
  meet : W.map ψ=U ⊓ V
  kill : ∀ w,H.mkQ (ψ w)=0 ↔ H.mkQ (φ w)=0
  act : ∀ w,Q (ψ w)=g (Q (φ w))

theorem adjust (inj:Function.Injective φ) (ran:φ.range=U) (meet:W.map φ=U ⊓ V)
    (sur:Function.Surjective (Q.domRestrict U)) (ker:Q.ker=H)
    (keep:((U ⊓ V).map Q).map g.toLinearMap=(U ⊓ V).map Q) :
    ∃ψ,Adjusted U V H W φ ψ Q g := by
  obtain ⟨e,eu,em,act⟩:=lift_flag U (U ⊓ V) inf_le_left Q g sur keep
  let ψ:=e.toLinearMap.comp φ
  have h (w:C m): Q (ψ w)=g (Q (φ w)):=act (φ w) (by rw [←ran];exact ⟨w,rfl⟩)
  refine ⟨ψ,e.injective.comp inj,?_,?_,?_,h⟩
  · unfold ψ
    rw [LinearMap.range_comp,ran,eu]
  · exact (Submodule.map_comp φ e.toLinearMap W).trans (by rw [meet,em])
  intro w
  rw [←kill_iff ker,←kill_iff ker,h,LinearEquiv.map_eq_zero_iff]

theorem Adjusted.rank (r:Adjusted U V H W φ ψ Q g) (P:Submodule ℂ (C m)) :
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

theorem Adjusted.size (r:Adjusted U V H W φ ψ Q g) (s:C m) (x:ℂ) :
    finrank ℂ ↥(W.map (project54 H ψ s x))=finrank ℂ ↥(W.map (project54 H φ s x)) :=
  (projected_dim H ψ s x W).trans ((r.rank _).trans (projected_dim H φ s x W).symm)

#print axioms adjust
#print axioms Adjusted.rank
#print axioms Adjusted.size
end
end RectangularH3.U2Jan.High77
