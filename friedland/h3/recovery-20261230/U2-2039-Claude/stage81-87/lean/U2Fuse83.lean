import U2Overlap82
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {P Q K l d e x m : ℕ} {σ : Type}
variable {v w u:ℕ}

theorem loss83 (A:Submodule ℂ (Tx82 (v+1) l)) (B:Submodule ℂ (Tx82 (w+1) l))
    (g:(Fin l→ℂ)≃ₗ[ℂ](Fin l→ℂ)):
    finrank ℂ (placed82 A B g) ≤ finrank ℂ ↥(slice82 A ⊓ (slice82 B).map g.toLinearMap):=by
  let D:=placed82 A B g
  let F:D→ₗ[ℂ](Fin l→ℂ):=(LinearMap.proj 0).domRestrict D
  have inj:Function.Injective F:=by
    intro t t' h
    have e:=(overlap82 A B g _ t.property).1
    have e':=(overlap82 A B g _ t'.property).1
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero=>exact h
    | succ i=>exact congrFun (e.trans e'.symm) i
  have sub:LinearMap.range F ≤ slice82 A ⊓ (slice82 B).map g.toLinearMap:=by
    rintro _ ⟨t,rfl⟩
    exact (overlap82 A B g _ t.property).2
  exact (LinearMap.finrank_range_of_inj inj).symm.le.trans (finrank_mono sub)

private theorem sum83 {A B C D x y p q l:ℕ} (h1:C+x≤A) (h2:D+y≤B) (h0:q≤x+y-l) (r:p+q=A+B): min (A+B) (C+D+l) ≤ p:=by omega

theorem fuse83 (A:Submodule ℂ (Tx82 (v+1) l)) (B:Submodule ℂ (Tx82 (w+1) l)):
    ∃g:(Fin l→ℂ)≃ₗ[ℂ](Fin l→ℂ),
    min (finrank ℂ A+finrank ℂ B) (finrank ℂ (A.map (strip82 v l))+
      finrank ℂ (B.map (strip82 w l))+l) ≤
    finrank ℂ ↥(A.map (rowMap (insert82 (embL v w))) ⊔
      (B.map (spin82 (w+1) g).toLinearMap).map (rowMap (insert82 (embR v w)))):=by
  obtain ⟨g,hg⟩:=cross81 (slice82 A) (slice82 B)
  refine ⟨g,?_⟩
  rw [Module.finrank_pi,Fintype.card_fin] at hg
  have h0:=(loss83 A B g).trans hg
  unfold placed82 at h0
  have h1:=slice_dim82 A
  have h2:=slice_dim82 B
  let f:=rowMap (l:=l) (insert82 (embL v w))
  let f':=rowMap (l:=l) (insert82 (embR v w))
  have fi:Function.Injective f:=rowMap_injective _ (insert_inj82 (embL_injective v w))
  have fj:Function.Injective f':=rowMap_injective _ (insert_inj82 (embR_injective v w))
  have r:=Submodule.finrank_sup_add_finrank_inf_eq (A.map f) ((B.map (spin82 (w+1) g).toLinearMap).map f')
  rw [←(Submodule.equivMapOfInjective f fi A).finrank_eq,
      ←(Submodule.equivMapOfInjective f' fj _).finrank_eq,LinearEquiv.finrank_map_eq] at r
  exact sum83 h1 h2 h0 r

theorem spin_tensor83 (g:(Fin l→ℂ)≃ₗ[ℂ](Fin l→ℂ)) (y:Fin v→ℂ) (z:Fin l→ℂ):
    spin82 v g (tensor y z)=tensor y (g z):=by
  funext i
  exact map_smul g (y i) z

namespace Pack77

def space (a:Pack77 P d K l ℂ):=span ℂ (a.group 0)

def by_row (a:Pack77 P d K l ℂ) (f:(Fin K→ℂ)→ₗ[ℂ](Fin x→ℂ)):
    Pack77 P d x l ℂ:=⟨a.s,a.v,fun i=>f (a.Y i),a.z,a.W⟩
def by_col (a:Pack77 P d K l ℂ) (g:(Fin l→ℂ)≃ₗ[ℂ](Fin l→ℂ)):
    Pack77 P d K l ℂ:=⟨a.s,a.v,a.Y,fun i=>g (a.z i),a.W⟩

theorem row_space (a:Pack77 P d K l ℂ) (f:(Fin K→ℂ)→ₗ[ℂ](Fin x→ℂ)):
    a.space.map (rowMap f)=(a.by_row f).space:=by
  unfold space
  rw [Submodule.map_span]
  apply le_antisymm
  · exact span_mono (family69_rowMap _ _ _ _ _ _ _ _)
  apply span_mono
  rintro _ (⟨h,rfl⟩|⟨h,t,ht,rfl⟩)
  · exact ⟨_,.inl ⟨h,rfl⟩,by rw [rowMap_tensor];rfl⟩
  refine ⟨_,.inr ⟨h,t,ht,rfl⟩,?_⟩
  rw [rowMap_tensor,map_sum]
  simp only [map_smul]
  rfl

theorem col_space (a:Pack77 P d K l ℂ) (g:(Fin l→ℂ)≃ₗ[ℂ](Fin l→ℂ)):
    a.space.map (spin82 K g).toLinearMap ≤ (a.by_col g).space:=by
  unfold space
  rw [Submodule.map_span]
  apply span_mono
  rintro _ ⟨_,(⟨h,rfl⟩|⟨h,t,ht,rfl⟩),rfl⟩
  · exact .inl ⟨h,spin_tensor83 g _ _⟩
  exact .inr ⟨h,t,ht,spin_tensor83 g _ _⟩

end Pack77
#print axioms fuse83
#print axioms Pack77.row_space
#print axioms Pack77.col_space
end
end RectangularH3.U2Jan
