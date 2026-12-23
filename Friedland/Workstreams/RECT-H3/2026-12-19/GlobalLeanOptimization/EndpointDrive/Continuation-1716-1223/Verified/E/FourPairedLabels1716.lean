import FourPairedSlots1550
import FourPairedRightSlots1550
import FourPairedFresh1550
import FourPairedRootRoster1630
namespace RectangularH3.Four.V24
open scoped Classical
noncomputable section

abbrev PairedSideSlot1716 (l q v:ℕ) := (Fin l×Fin (q-1))⊕Fin v
abbrev PairedFactorSlot1716 (l q v:ℕ) := PairedSideSlot1716 l q v ⊕ Fin l

/-- Put actual side roots into their full factor roster; the fixed central
factor has its own disjoint labels. The retained donor labels are K and
the extra labels are J, precisely the stationary tail coordinates. -/
theorem paired_factor_roster1716 {l q v δ:ℕ}
    (hq:0<q) (hδ:δ≤q*l+v)
    (J K:Fin δ↪PairedSideSlot1716 l q v) (hJK:∀s t,J s≠K t)
    (u:PairedSideSlot1716 l q v→ℂ) (tB:Fin l→ℂ)
    (hiB:Function.Injective tB) (hSide:∀a b,u a=u b→
      a=b∨(∃s,a=J s∧b=K s)∨(∃s,a=K s∧b=J s))
    (hEq:∀s,u (J s)=u (K s)) (hSep:∀a j,u a≠tB j) :
    ∃ (e:PairedFactorSlot1716 l q v≃Fin ((q*l+v-δ)+δ))
      (sel:Fin δ↪Fin (q*l+v-δ)) (t:Fin (q*l+v-δ)→ℂ),
      Function.Injective t ∧
      (∀s,e (Sum.inl (J s))=Fin.natAdd (q*l+v-δ) s) ∧
      (∀s,e (Sum.inl (K s))=Fin.castAdd δ (sel s)) ∧
      ∀x,Sum.elim u tB x=t (pairedIndex1520 sel (e x)) := by
  classical
  let J':Fin δ↪PairedFactorSlot1716 l q v:=J.trans Function.Embedding.inl
  let K':Fin δ↪PairedFactorSlot1716 l q v:=K.trans Function.Embedding.inl
  have hDis:∀s t,K' s≠J' t:=by
    intro s t he
    exact hJK t s (Sum.inl.inj he).symm
  have hCard:Fintype.card (PairedFactorSlot1716 l q v)=(q*l+v-δ)+δ:=by
    simp only [PairedFactorSlot1716,PairedSideSlot1716,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    have hq' : q-1+1=q := by omega
    have hMul:l*(q-1)+l=q*l:=by
      calc
        l*(q-1)+l=l*((q-1)+1):=by ring
        _=l*q:=by rw [hq']
        _=q*l:=Nat.mul_comm _ _
    omega
  have hOnly:∀a b:PairedFactorSlot1716 l q v,Sum.elim u tB a=Sum.elim u tB b→
      a=b∨(∃s,a=K' s∧b=J' s)∨(∃s,a=J' s∧b=K' s):=by
    intro a b he
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        rcases hSide a b he with h|h|h
        · exact .inl (congrArg Sum.inl h)
        · obtain ⟨s,rfl,rfl⟩:=h
          exact .inr (.inr ⟨s,rfl,rfl⟩)
        · obtain ⟨s,rfl,rfl⟩:=h
          exact .inr (.inl ⟨s,rfl,rfl⟩)
      | inr b=>exact (hSep a b he).elim
    | inr a=>
      cases b with
      | inl b=>exact (hSep b a he.symm).elim
      | inr b=>exact .inl (congrArg Sum.inr (hiB he))
  exact paired_root_roster1630 hCard K' J' hDis (Sum.elim u tB)
    (fun s=>(hEq s).symm) hOnly

theorem paired_side_values1716 {l q v δ:ℕ}
    (J K:Fin δ↪PairedSideSlot1716 l q v) (hJK:∀s t,J s≠K t)
    (S:Finset ℂ):
    ∃u:PairedSideSlot1716 l q v→ℂ,
      (∀a,u a∉S) ∧ (∀s,u (J s)=u (K s)) ∧
      ∀a b,u a=u b→a=b∨(∃s,a=J s∧b=K s)∨(∃s,a=K s∧b=J s) := by
  classical
  obtain ⟨u,hi,hu⟩:=paired_fresh_roots1550 (ι:=PairedSideSlot1716 l q v) S
  refine ⟨u∘pairedCollapse1550 J K,fun a=>hu _,?_,?_⟩
  · intro s
    simp only [Function.comp_apply,paired_collapse_donor1550 J K hJK,paired_collapse_partner1550]
  · intro a b he
    exact paired_collapse_eq1550 J K hJK a b (hi he)

#print axioms paired_factor_roster1716
#print axioms paired_side_values1716
end
end RectangularH3.Four.V24
