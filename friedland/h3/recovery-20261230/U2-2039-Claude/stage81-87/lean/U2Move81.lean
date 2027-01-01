import U2Joint80
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {P Q K l d e x m : ℕ} {σ : Type}

section
variable {V V':Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup V'] [Module ℂ V']

theorem smaller81 (A:Submodule ℂ V) {n:ℕ} (hn:n≤finrank ℂ A):
    ∃ B:Submodule ℂ V,B≤A ∧ finrank ℂ B=n:=by
  let u : Fin n ↪ Fin (finrank ℂ A):=Fin.castLEEmb hn
  let b:=Module.finBasis ℂ A
  have hb:LinearIndependent ℂ (A.subtype ∘ (b ∘ u)) :=
    (b.linearIndependent.comp u u.injective).map' _ (LinearMap.ker_eq_bot.mpr A.injective_subtype)
  refine ⟨span ℂ (Set.range (A.subtype ∘ (b ∘ u))),span_le.mpr ?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (b (u i)).property
  rw [finrank_span_eq_card hb,Fintype.card_fin]

theorem move81 (A B:Submodule ℂ V) (h:finrank ℂ A=finrank ℂ B) :
    ∃g:V≃ₗ[ℂ]V, A.map g.toLinearMap=B:=by
  let f:=LinearEquiv.ofFinrankEq A B h
  obtain ⟨g,hg⟩:=Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g,?_⟩
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact (hg ⟨v,hv⟩) ▸ (f ⟨v,hv⟩).property
  intro v hv
  obtain ⟨w,hw⟩:=f.surjective ⟨v,hv⟩
  exact ⟨w,w.property,(hg w).symm.trans (congrArg Subtype.val hw)⟩

theorem cross81 (A B:Submodule ℂ V):
    ∃g:V≃ₗ[ℂ]V, finrank ℂ ↥(A ⊓ B.map g.toLinearMap) ≤ finrank ℂ A+finrank ℂ B-finrank ℂ V:=by
  obtain ⟨C,hC⟩:=A.exists_isCompl
  obtain ⟨B',b,bh⟩:=smaller81 B (min_le_left (finrank ℂ B) (finrank ℂ C))
  obtain ⟨C',c,ch⟩:=smaller81 C (min_le_right (finrank ℂ B) (finrank ℂ C))
  obtain ⟨g,hg⟩:=move81 B' C' (bh.trans ch.symm)
  refine ⟨g,?_⟩
  have cc:C'≤B.map g.toLinearMap:=hg ▸ Submodule.map_mono (f:=g.toLinearMap) b
  have ds: A ⊓ C'=⊥:=(hC.disjoint.mono_right c).eq_bot
  have h1:=Submodule.finrank_sup_add_finrank_inf_eq A C'
  rw [ds,finrank_bot] at h1
  have h2:=Submodule.finrank_mono (sup_le_sup_left cc A)
  have h3:=Submodule.finrank_sup_add_finrank_inf_eq A (B.map g.toLinearMap)
  rw [LinearEquiv.finrank_map_eq] at h3
  have h4:=Submodule.finrank_add_eq_of_isCompl hC
  omega

theorem proj81 (F:V→ₗ[ℂ]V') (A:Submodule ℂ V):
    finrank ℂ (A.map F)+finrank ℂ ↥(A ⊓ LinearMap.ker F)=finrank ℂ A:=by
  have h:=LinearMap.finrank_range_add_finrank_ker (F.domRestrict A)
  rw [LinearMap.range_domRestrict] at h
  have hk:LinearMap.ker (F.domRestrict A)=(LinearMap.ker F).comap A.subtype:=by
    ext x
    rfl
  have h2:finrank ℂ ((LinearMap.ker F).comap A.subtype)=finrank ℂ ↥(A ⊓ LinearMap.ker F):=by
    rw [←map_comap_subtype]
    exact (Submodule.equivMapOfInjective A.subtype A.injective_subtype _).finrank_eq
  rwa [hk,h2] at h

end
#print axioms cross81
#print axioms proj81
end
end RectangularH3.U2Jan
