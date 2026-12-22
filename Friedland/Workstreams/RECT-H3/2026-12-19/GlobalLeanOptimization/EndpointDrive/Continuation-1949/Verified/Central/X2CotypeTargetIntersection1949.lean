import X2CotypeAdaptedTarget1949

namespace RectangularH3.X2
open Module Submodule LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]
variable {A P E : Type*} [Fintype A] [Fintype P] [Fintype E]

/-- Read the adapted columns back into the actual ambient intersection
banks, at their exact cotype dimensions. -/
theorem x2_cotype_target_intersection1949 (Own Next Out : Submodule K V)
    (hNO : Disjoint (Own ⊓ Next) (Own ⊓ Out))
    (hn : Own ⊔ Next = ⊤) (ho : Own ⊔ Out = ⊤)
    (hA : Fintype.card A = finrank K Own + finrank K Next - finrank K V)
    (hP : Fintype.card P = finrank K Own + finrank K Out - finrank K V)
    (hE : finrank K Own = Fintype.card A + Fintype.card P + Fintype.card E) :
    ∃ c : A ⊕ P ⊕ E → V, LinearIndependent K c ∧
      (∀ i, c (.inl i) ∈ Own ⊓ Next) ∧
      (∀ i, c (.inr (.inl i)) ∈ Own ⊓ Out) ∧
      (∀ i, c (.inr (.inr i)) ∈ Own) := by
  let N := Next.comap Own.subtype
  let O := Out.comap Own.subtype
  have hN : N.map Own.subtype = Own ⊓ Next := by
    change (Next.comap Own.subtype).map Own.subtype = _
    rw [Submodule.map_comap_eq,Submodule.range_subtype]
  have hO : O.map Own.subtype = Own ⊓ Out := by
    change (Out.comap Own.subtype).map Own.subtype = _
    rw [Submodule.map_comap_eq,Submodule.range_subtype]
  have hDis : Disjoint N O := by
    rw [disjoint_iff]
    apply le_antisymm _ bot_le
    intro v hv
    have hv' : (v : V) ∈ Own ⊓ Next := hN ▸ ⟨v,hv.1,rfl⟩
    have hv'' : (v : V) ∈ Own ⊓ Out := hO ▸ ⟨v,hv.2,rfl⟩
    exact (Submodule.mem_bot K).2 (Subtype.ext ((Submodule.mem_bot K).1 (hNO.le_bot ⟨hv',hv''⟩)))
  have ha : finrank K N = Fintype.card A := by
    have hd := Submodule.finrank_sup_add_finrank_inf_eq Own Next
    rw [hn,finrank_top] at hd
    rw [(Submodule.equivMapOfInjective Own.subtype Own.subtype_injective N).finrank_eq,hN]
    omega
  have hp : finrank K O = Fintype.card P := by
    have hd := Submodule.finrank_sup_add_finrank_inf_eq Own Out
    rw [ho,finrank_top] at hd
    rw [(Submodule.equivMapOfInjective Own.subtype Own.subtype_injective O).finrank_eq,hO]
    omega
  obtain ⟨c,hc,hcn,hco,hce⟩ := x2_cotype_adapted_target1949 Own N O hDis ha hp hE
  exact ⟨c,hc,fun i => hN ▸ hcn i,fun i => hO ▸ hco i,hce⟩

#print axioms x2_cotype_target_intersection1949
end RectangularH3.X2
