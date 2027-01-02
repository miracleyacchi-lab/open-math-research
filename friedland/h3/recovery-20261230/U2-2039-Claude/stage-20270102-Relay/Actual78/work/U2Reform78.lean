import U2Stronger78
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

theorem sizes (h:Admissible D F) (j:Fin a) :
    (F j).range=U j ∧ (D.f j).W.map (F j)=U j ⊓ U (next59 j) ∧
    (∀w∈(D.f j).W,project54 (U (B j)) (F j) (D.S j).s (D.S j).y w=0 ↔ w∈(D.f j).E) ∧
    finrank ℂ ↥((D.f j).W.map (project54 (U (B j)) (F j) (D.S j).s (D.S j).x))=T.d j.val ∧
    finrank ℂ ↥((D.f j).W.map (project54 (U (B j)) (F j) (D.S j).s (D.S j).y))=T.d j.val-kept T z j.val := by
  obtain ⟨sub,d,_,_,inj,ran,meet,dx,dy⟩:=D.sizes j
  obtain ⟨inj',px,py,_⟩:=h.2 j
  obtain ⟨sc,sm,kill⟩:=h.1 j
  let P:=(D.f j).W
  let H:=U (B j)
  let s:=(D.S j).s
  let y:=(D.S j).y
  have ly:finrank ℂ ↥(P.map (project54 H (D.f j).φ s y))≤finrank ℂ ↥(P.map (project54 H (F j) s y)):=by
    rw [projected_dim,projected_dim]
    exact py
  obtain ⟨ey,ke⟩:=thin_kernel _ _ _ ly (by
    intro w hw e
    have k:=kill w (((D.f j).kernel _ hw).mp e)
    change (U (B j)).mkQ (F j (diagonal (weight (D.S j).s (D.S j).y) w))=0
    rwa [←LinearMap.mem_ker,Submodule.ker_mkQ])
  refine ⟨?_,?_,fun w hw=>(ke w hw).trans ((D.f j).kernel w hw),?_,ey.trans dy⟩
  · apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨w,rfl⟩; exact sc w
    rw [←ran,LinearMap.finrank_range_of_inj inj,LinearMap.finrank_range_of_inj inj']
  · apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨w,hw,rfl⟩;exact sm w hw
    rw [←meet,←LinearMap.range_domRestrict,←LinearMap.range_domRestrict]
    exact (LinearMap.finrank_range_of_inj (f:=(F j).domRestrict P) (inj'.comp P.injective_subtype)).trans
      (LinearMap.finrank_range_of_inj (f:=(D.f j).φ.domRestrict P) (inj.comp P.injective_subtype)).symm
  apply le_antisymm
  · rw [←LinearMap.range_domRestrict,←d]
    exact LinearMap.finrank_range_le _
  rw [←dx,projected_dim,projected_dim]
  exact px

def renewed (pr:Admissible D F) : Assembly T a b z U where
  S:=D.S
  sites:=D.sites
  f:=fun j=>⟨(D.f j).W,(D.f j).E,F j,(D.f j).support,(sizes D F pr j).2.2.1⟩
  sizes:=by
    intro j
    obtain ⟨sub,d,e,ax,_⟩:=D.sizes j
    obtain ⟨r,m,_,xy⟩:=sizes D F pr j
    exact ⟨sub,d,e,ax,(pr.2 j).1,r,m,xy⟩

theorem large (pr:Admissible D F) (lg:D.Large) : (renewed D F pr).Large :=
  fun j=>(lg j).trans (pr.2 j).2.2.2

#print axioms sizes
#print axioms large
end Relax
end Glue78
end
end RectangularH3.U2Jan.High77
