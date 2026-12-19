import CoreFanFoldedKernelComplement523

namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
noncomputable section

theorem folded_quotient_cover525 {V W : Type*} {I : Type*} [Fintype I]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    (A : V →ₗ[ℂ] W) (F : I → V) (hLin : LinearIndependent ℂ (A ∘ F))
    (hSpan : Submodule.span ℂ (Set.range (A ∘ F))=range A) :
    let U := Submodule.span ℂ (Set.range F)
    Function.Surjective (U.mkQ.domRestrict (ker A)) := by
  dsimp only
  let U := Submodule.span ℂ (Set.range F)
  have h := (folded_kernel_complement523 A ⊤ F (fun _ => Submodule.mem_top)
    hLin (by simpa only [Submodule.map_top] using hSpan)).2
  rw [top_inf_eq] at h
  intro q
  obtain ⟨v,rfl⟩ := U.mkQ_surjective q
  have hv : v ∈ U ⊔ ker A := h.symm ▸ Submodule.mem_top
  obtain ⟨u,hu,w,hw,he⟩ := Submodule.mem_sup.mp hv
  refine ⟨⟨w,hw⟩,?_⟩
  change U.mkQ w = U.mkQ v
  rw [← he,map_add]
  have hu0 : U.mkQ u=0 := mem_ker.mp (U.ker_mkQ.symm ▸ hu)
  rw [hu0,zero_add]

theorem folded_quotient_cover_of_width525 {V W : Type*} {I : Type*} [Fintype I]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (A : V →ₗ[ℂ] W) (F : I → V)
    (hLin : LinearIndependent ℂ (A ∘ F)) (hWidth : finrank ℂ (range A)=Fintype.card I) :
    let U := Submodule.span ℂ (Set.range F)
    Function.Surjective (U.mkQ.domRestrict (ker A)) := by
  apply folded_quotient_cover525 A F hLin
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_range_self A (F i)
  · rw [finrank_span_eq_card hLin,hWidth]

#print axioms folded_quotient_cover_of_width525
#print axioms folded_quotient_cover525
end
end RectangularH3.FortyEight.SmallWide
