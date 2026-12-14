import Compression
namespace ResearchVerification.Friedland.RectH2.JointEvaluationChart

theorem avoid {I J N : Type} [Fintype I] [Fintype J] [Fintype N]
    (r : N → ℂ) (lam : I → ℂ) (hi : Function.Injective r) (hn : ∀ i,r i≠0)
    (hli : Function.Injective lam) (hln : ∀ i,lam i≠0) (ha : ∀ i o,r o≠lam i) :
    ∃ z : N ⊕ J → ℂ, Function.Injective z ∧ (∀ i,z i≠0) ∧
      (∀ i o,z o≠lam i) ∧ ∀ o,z (.inl o)=r o := by
  let f := Sum.elim r lam
  have hf : Function.Injective f := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (hi h)
    · exact (ha y x h).elim
    · exact (ha x y h.symm).elim
    · exact congrArg Sum.inr (hli h)
  have hz : ∀ t,f t≠0 := by
    rintro (x|x)
    · exact hn x
    · exact hln x
  obtain ⟨v,hv,h₀,he⟩ := extend_nodes (J:=J) f hf hz
  let e : N ⊕ J → (N ⊕ I) ⊕ J := Sum.map Sum.inl id
  have hin : Function.Injective e := by
    rintro (x|x) (y|y) h <;> simp [e] at h ⊢ <;> exact h
  refine ⟨v ∘ e,hv.comp hin,fun _ => h₀ _,?_,fun o => he (.inl o)⟩
  intro i t h
  have h₁ : e t=.inl (.inr i) := hv (h.trans (he (.inr i)).symm)
  cases t <;> simp [e] at h₁
end ResearchVerification.Friedland.RectH2.JointEvaluationChart
