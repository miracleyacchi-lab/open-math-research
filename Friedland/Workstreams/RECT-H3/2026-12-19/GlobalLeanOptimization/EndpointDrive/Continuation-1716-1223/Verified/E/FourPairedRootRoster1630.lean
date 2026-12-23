import FourPairedFresh1550
import FourPairedRoster1520
namespace RectangularH3.Four.V24
open scoped Classical
noncomputable section

/-- Exact relabelling of all polynomial factor root positions.  Remove
precisely the partner slots K, enumerate the remaining original slots,
and read every repeated evaluation at its retained donor J.  In
particular the ordinary t-list, physical embedding sel and test labels
come from one roster, never from separate choices. -/
theorem paired_root_roster1630 {ι : Type*} [Fintype ι] {M δ : ℕ}
    (hcard : Fintype.card ι = M+δ)
    (J K : Fin δ ↪ ι) (hDis : ∀s u,J s≠K u)
    (a : ι→ℂ)
    (hEq : ∀s,a (J s)=a (K s))
    (hOnly : ∀x y,a x=a y → x=y ∨
      (∃s,x=J s ∧ y=K s) ∨ (∃s,x=K s ∧ y=J s)) :
    ∃ (e : ι ≃ Fin (M+δ)) (sel : Fin δ ↪ Fin M) (t : Fin M→ℂ),
      Function.Injective t ∧
      (∀s,e (K s)=Fin.natAdd M s) ∧
      (∀s,e (J s)=Fin.castAdd δ (sel s)) ∧
      ∀x,a x=t (pairedIndex1520 sel (e x)) := by
  classical
  let S : Set ι := Set.range K
  have hSK : Fintype.card S=δ := by
    exact (Fintype.card_range K).trans (Fintype.card_fin δ)
  have hC : Fintype.card (Sᶜ : Set ι)=M := by
    rw [Fintype.card_compl_set,hcard,hSK]
    omega
  let eC : (Sᶜ : Set ι) ≃ Fin M := Fintype.equivFinOfCardEq hC
  let eK : Fin δ ≃ S := Equiv.ofInjective K K.injective
  let jC : Fin δ ↪ (Sᶜ : Set ι) :=
    ⟨fun s=>⟨J s,by rintro ⟨u,hu⟩;exact hDis s u hu.symm⟩,
      fun s u he=>J.injective (congrArg Subtype.val he)⟩
  let sel : Fin δ ↪ Fin M := jC.trans eC.toEmbedding
  let t : Fin M→ℂ := fun i=>a (eC.symm i).1
  -- Explicit equivalence: complement slots first, exact K labels last.
  let e : ι ≃ Fin (M+δ) :=
    (((Equiv.Set.sumCompl S).symm.trans (Equiv.sumComm _ _)).trans
      (Equiv.sumCongr eC eK.symm)).trans finSumFinEquiv
  have hKe (s:Fin δ):e (K s)=Fin.natAdd M s := by
    have hKS : K s ∈ S := ⟨s,rfl⟩
    unfold e
    rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.trans_apply,
      Equiv.Set.sumCompl_symm_apply_of_mem hKS]
    change Fin.natAdd M (eK.symm ⟨K s,hKS⟩)=Fin.natAdd M s
    exact congrArg (Fin.natAdd M) (eK.symm_apply_apply s)
  have hCe (x:(Sᶜ : Set ι)):e x.1=Fin.castAdd δ (eC x) := by
    unfold e
    rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.trans_apply,
      Equiv.Set.sumCompl_symm_apply_compl x]
    rfl
  refine ⟨e,sel,t,?_,hKe,fun s=>hCe (jC s),?_⟩
  · intro i j he
    rcases hOnly (eC.symm i).1 (eC.symm j).1 he with h|h|h
    · exact eC.symm.injective (Subtype.ext h)
    · obtain ⟨s,_,hs⟩:=h
      exact ((eC.symm j).property ⟨s,hs.symm⟩).elim
    · obtain ⟨s,hs,_⟩:=h
      exact ((eC.symm i).property ⟨s,hs.symm⟩).elim
  · intro x
    by_cases hx:x∈S
    · obtain ⟨s,rfl⟩:=hx
      rw [hKe,←hEq s]
      simp only [pairedIndex1520,Fin.addCases_right,t]
      change a (J s)=a (eC.symm (eC (jC s))).1
      rw [eC.symm_apply_apply]
      rfl
    · rw [hCe ⟨x,hx⟩]
      simp [pairedIndex1520,t]

#print axioms paired_root_roster1630
end
end RectangularH3.Four.V24
