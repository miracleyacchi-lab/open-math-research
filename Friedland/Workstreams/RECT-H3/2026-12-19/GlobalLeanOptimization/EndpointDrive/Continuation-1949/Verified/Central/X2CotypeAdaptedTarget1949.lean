import X2CotypeSourceBasis1419
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.X2
open Module Set

universe v
variable {K : Type*} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
variable {A P E : Type*} [Fintype A] [Fintype P] [Fintype E]

/-- Adapted target columns in the actual owner bank.  The two constrained
banks are independent because they are disjoint subspaces of that bank;
only the remaining complement is arbitrary. -/
theorem x2_cotype_adapted_target1949 (U : Submodule K V) [FiniteDimensional K U]
    (N O : Submodule K U) (hNO : Disjoint N O)
    (hA : finrank K N = Fintype.card A) (hP : finrank K O = Fintype.card P)
    (hE : finrank K U = Fintype.card A + Fintype.card P + Fintype.card E) :
    ∃ c : A ⊕ P ⊕ E → V,
      LinearIndependent K c ∧ (∀ i, c (.inl i) ∈ N.map U.subtype) ∧
      (∀ i, c (.inr (.inl i)) ∈ O.map U.subtype) ∧ (∀ i, c (.inr (.inr i)) ∈ U) := by
  classical
  let a := (Module.finBasisOfFinrankEq K N hA).reindex (Fintype.equivFin A).symm
  let p := (Module.finBasisOfFinrankEq K O hP).reindex (Fintype.equivFin P).symm
  let aU := fun i => (a i : U)
  let pU := fun i => (p i : U)
  have hA' : LinearIndependent K aU := a.linearIndependent.map' N.subtype N.ker_subtype
  have hP' : LinearIndependent K pU := p.linearIndependent.map' O.subtype O.ker_subtype
  have haN : Submodule.span K (Set.range aU) ≤ N :=
    Submodule.span_le.mpr (fun _ ⟨i,hi⟩ => hi ▸ (a i).2)
  have hpO : Submodule.span K (Set.range pU) ≤ O :=
    Submodule.span_le.mpr (fun _ ⟨i,hi⟩ => hi ▸ (p i).2)
  have h : LinearIndependent K (Sum.elim aU pU) := hA'.sum_type hP' (hNO.mono haN hpO)
  obtain ⟨F,b,hb⟩ : ∃ F : Type v, ∃ b : Basis ((A ⊕ P) ⊕ F) K U,
      ∀ i, b (Sum.inl i) = Sum.elim aU pU i := by
    refine ⟨_,Basis.sumExtend h,?_⟩
    intro i
    simp [Basis.sumExtend]
    rfl
  let _ : Fintype F := by
    let _ : Fintype ((A ⊕ P) ⊕ F) := FiniteDimensional.fintypeBasisIndex b
    exact Fintype.ofInjective (Sum.inr : F → (A ⊕ P) ⊕ F) Sum.inr_injective
  have he : Fintype.card E = Fintype.card F := by
    have h' := Module.finrank_eq_card_basis b
    simp only [Fintype.card_sum] at h'
    omega
  let i := (Equiv.sumAssoc A P E).symm.trans
    (Equiv.sumCongr (Equiv.refl (A ⊕ P)) (Fintype.equivOfCardEq he))
  refine ⟨fun j => (b (i j) : V), (b.linearIndependent.comp i i.injective).map' U.subtype U.ker_subtype,?_,?_,?_⟩
  · intro j
    change (b (.inl (.inl j)) : V) ∈ _
    rw [hb]
    exact ⟨aU j,(a j).2,rfl⟩
  · intro j
    change (b (.inl (.inr j)) : V) ∈ _
    rw [hb]
    exact ⟨pU j,(p j).2,rfl⟩
  · intro j
    exact (b (i (.inr (.inr j)))).2

#print axioms x2_cotype_adapted_target1949
end RectangularH3.X2
