import PaperSlotSewn67
namespace RectangularH3.Paper
section
variable {K U S V Q I : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup S] [Module K S]
  [AddCommGroup V] [Module K V] [AddCommGroup Q] [Module K Q]

theorem sewn_surjective68 (F : U →ₗ[K] V) (C : S →ₗ[K] V) (ψ : S →ₗ[K] Q)
    (hF : Function.Surjective F) (hψ : Function.Surjective ψ) :
    Function.Surjective (sewnMap F C ψ) := by
  rintro ⟨v,q⟩
  obtain ⟨s,hs⟩ := hψ q
  obtain ⟨u,hu⟩ := hF (v-C s)
  exact ⟨(u,s),by rw [sewn_apply,hu,hs,sub_add_cancel]⟩

theorem sewn_span_of_projection68 (F : U →ₗ[K] V) (C : S →ₗ[K] V) (ψ : S →ₗ[K] Q)
    (g : I → U × S) (hg : ∀ i, g i ∈ LinearMap.ker (sewnMap F C ψ))
    (hproj : Submodule.span K (Set.range (fun i => (g i).2))=LinearMap.ker ψ) :
    LinearMap.ker (sewnMap F C ψ) =
      (LinearMap.ker F).map (LinearMap.inl K U S) ⊔ Submodule.span K (Set.range g) := by
  let π := LinearMap.snd K U S
  let G := Submodule.span K (Set.range g)
  have hG : G ≤ LinearMap.ker (sewnMap F C ψ) :=
    Submodule.span_le.2 (by rintro _ ⟨i,rfl⟩; exact hg i)
  have hMap : G.map π = LinearMap.ker ψ := by
    change (Submodule.span K (Set.range g)).map π = _
    rw [Submodule.map_span,← hproj]
    congr 1
    ext s
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨g i,⟨i,rfl⟩,rfl⟩
  apply le_antisymm
  · intro p hp
    have hps : p.2 ∈ LinearMap.ker ψ :=
      congrArg Prod.snd (show sewnMap F C ψ p=0 from hp)
    obtain ⟨q,hq,hEq⟩ := Submodule.mem_map.mp (show p.2 ∈ G.map π from hMap.symm ▸ hps)
    have hdiff := (LinearMap.ker (sewnMap F C ψ)).sub_mem hp (hG hq)
    have hs : (p-q).2=0 := sub_eq_zero.mpr hEq.symm
    have hc : (p-q).1 ∈ LinearMap.ker F := by
      have h := congrArg Prod.fst (show sewnMap F C ψ (p-q)=0 from hdiff)
      change F (p-q).1+C (p-q).2=0 at h
      rw [hs,map_zero,add_zero] at h
      exact h
    have hi : p-q ∈ (LinearMap.ker F).map (LinearMap.inl K U S) :=
      Submodule.mem_map.mpr ⟨(p-q).1,hc,Prod.ext rfl hs.symm⟩
    have h := Submodule.add_mem_sup hi hq
    rw [sub_add_cancel] at h
    exact h
  · refine sup_le ?_ hG
    intro x hx
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hx
    change (F u+C 0,ψ 0)=0
    simp [show F u=0 from hu]
end
#print axioms sewn_surjective68
#print axioms sewn_span_of_projection68
end RectangularH3.Paper
