import CoreFanFoldedActualLocal513

namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
noncomputable section

theorem folded_kernel_complement523 {V W : Type*} {I : Type*} [Fintype I]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    (A : V →ₗ[ℂ] W) (Z : Submodule ℂ V) (F : I → V)
    (hZ : ∀ i, F i∈Z) (hLin : LinearIndependent ℂ (A ∘ F))
    (hSpan : Submodule.span ℂ (Set.range (A ∘ F))=Z.map A) :
    let U := Submodule.span ℂ (Set.range F)
    Disjoint U (Z ⊓ ker A) ∧ U ⊔ (Z ⊓ ker A)=Z := by
  classical
  dsimp only
  let U := Submodule.span ℂ (Set.range F)
  have hUZ : U ≤ Z := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hZ i)
  have hMap : U.map A = Z.map A := by
    rw [show U = Submodule.span ℂ (Set.range F) from rfl,Submodule.map_span,
      ← Set.range_comp]
    exact hSpan
  have huLin := LinearIndependent.of_comp A hLin
  have hCard : finrank ℂ U=Fintype.card I := finrank_span_eq_card huLin
  have hCard' : finrank ℂ (U.map A)=Fintype.card I := by
    rw [hMap,←hSpan,finrank_span_eq_card hLin]
  let B := A.comp U.subtype
  have hB : range B = U.map A := by rw [show B=A.comp U.subtype from rfl,
    LinearMap.range_comp,Submodule.range_subtype]
  have hZero : ker B=⊥ := by
    have h := B.finrank_range_add_finrank_ker
    rw [hB,hCard',hCard] at h
    exact Submodule.finrank_eq_zero.mp (by omega)
  refine ⟨?_,le_antisymm (sup_le hUZ inf_le_left) ?_⟩
  · apply disjoint_iff_inf_le.mpr
    rintro v ⟨hv,_,hA⟩
    have hh : (⟨v,hv⟩ : U) ∈ ker B := mem_ker.mpr (mem_ker.mp hA)
    rw [hZero] at hh
    have hh' := congrArg Subtype.val ((Submodule.mem_bot ℂ).mp hh)
    exact (Submodule.mem_bot ℂ).mpr hh'
  · intro z hz
    have hz' : A z ∈ U.map A := hMap.symm ▸ (Submodule.mem_map_of_mem hz)
    obtain ⟨u,hu,he⟩ := hz'
    apply Submodule.mem_sup.mpr
    refine ⟨u,hu,z-u,⟨Z.sub_mem hz (hUZ hu),mem_ker.mpr ?_⟩,by abel⟩
    rw [map_sub,he,sub_self]

#print axioms folded_kernel_complement523
end
end RectangularH3.FortyEight.SmallWide
