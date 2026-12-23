import FourV24OddBudget1225
namespace RectangularH3.Four.V24
open scoped Classical
noncomputable section

/-- The partner-labelled root is read from its actual donor slot. All
unpaired cells retain their own original label. -/
def pairedCollapse1550 {ι σ:Type} [Finite σ] (J K:σ↪ι) (a:ι) : ι :=
  if ha:∃s,K s=a then J (Classical.choose ha) else a

theorem paired_collapse_donor1550 {ι σ:Type} [Finite σ] (J K:σ↪ι)
    (hJK:∀s t,J s≠K t) (s:σ):
    pairedCollapse1550 J K (J s)=J s := by
  unfold pairedCollapse1550
  rw [dif_neg]
  rintro ⟨t,ht⟩
  exact hJK s t ht.symm

theorem paired_collapse_partner1550 {ι σ:Type} [Finite σ] (J K:σ↪ι) (s:σ):
    pairedCollapse1550 J K (K s)=J s := by
  unfold pairedCollapse1550
  let h:∃t,K t=K s:=⟨s,rfl⟩
  rw [dif_pos h]
  exact congrArg J (K.injective (Classical.choose_spec h))

/-- The only distinct labels with identical collapsed root are the
prescribed donor-partner pairs. -/
theorem paired_collapse_eq1550 {ι σ:Type} [Finite σ] (J K:σ↪ι)
    (_hJK:∀s t,J s≠K t) (a b:ι)
    (h:pairedCollapse1550 J K a=pairedCollapse1550 J K b) :
    a=b ∨ (∃s,a=J s∧b=K s) ∨ (∃s,a=K s∧b=J s) := by
  by_cases ha:∃s,K s=a
  · obtain ⟨s,rfl⟩:=ha
    rw [paired_collapse_partner1550] at h
    by_cases hb:∃s,K s=b
    · obtain ⟨t,rfl⟩:=hb
      rw [paired_collapse_partner1550] at h
      exact .inl (congrArg K (J.injective h))
    · right;right
      refine ⟨s,rfl,?_⟩
      unfold pairedCollapse1550 at h
      rw [dif_neg hb] at h
      exact h.symm
  · unfold pairedCollapse1550 at h
    rw [dif_neg ha] at h
    by_cases hb:∃s,K s=b
    · rw [dif_pos hb] at h
      right;left
      refine ⟨Classical.choose hb,h,(Classical.choose_spec hb).symm⟩
    · rw [dif_neg hb] at h
      exact .inl h

/-- Fresh distinct complex values outside a finite forbidden set,
specialized only to the original finite roster. -/
theorem paired_fresh_roots1550 {ι:Type} [Fintype ι] (S:Finset ℂ) :
    ∃t:ι→ℂ, Function.Injective t ∧ ∀i,t i∉S := by
  classical
  let U:Set ℂ:=(S:Set ℂ)ᶜ
  have hU:U.Infinite := S.finite_toSet.infinite_compl
  let _:Infinite U := hU.to_subtype
  let t:ι→U:=fun i=>Infinite.natEmbedding U ((Fintype.equivFin ι i).val)
  have ht:Function.Injective t:=fun a b he=> (Fintype.equivFin ι).injective
    (Fin.ext ((Infinite.natEmbedding U).injective he))
  exact ⟨fun i=>(t i).val,fun a b he=>ht (Subtype.ext he),fun i=>(t i).property⟩

#print axioms paired_collapse_donor1550
#print axioms paired_collapse_partner1550
#print axioms paired_collapse_eq1550
#print axioms paired_fresh_roots1550
end
end RectangularH3.Four.V24
