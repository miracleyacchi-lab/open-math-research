import FourPairedFresh1550
import FourPairedSlots1550
namespace RectangularH3.Four.V24
open scoped Classical
noncomputable section

/-- Give the δ actual slot pairs their common root, with no additional
collision and no collision within a fixed polynomial coordinate.
The central factor's finite root set and zero are avoided by S. -/
theorem paired_left_root_values1550 {l q δ:ℕ}
    (J K:Fin δ↪Fin l×Fin (q-1)) (hSame:∀s,(J s).2=(K s).2)
    (hDis:∀s t,J s≠K t) (S:Finset ℂ) :
    ∃t:Fin l→Fin (q-1)→ℂ,
      (∀j,Function.Injective (t j)) ∧
      (∀j i,t j i∉S) ∧
      (∀s,t (J s).1 (J s).2=t (K s).1 (K s).2) ∧
      (∀a b:Fin l×Fin (q-1),t a.1 a.2=t b.1 b.2→
         a=b∨(∃s,a=J s∧b=K s)∨(∃s,a=K s∧b=J s)) := by
  classical
  obtain ⟨u,hu,huS⟩:=paired_fresh_roots1550 (ι:=Fin l×Fin (q-1)) S
  let t:Fin l→Fin (q-1)→ℂ:=fun j i=>u (pairedCollapse1550 J K (j,i))
  have hChar(a b:Fin l×Fin (q-1))(he:t a.1 a.2=t b.1 b.2):
      a=b∨(∃s,a=J s∧b=K s)∨(∃s,a=K s∧b=J s) :=
    paired_collapse_eq1550 J K hDis a b (hu he)
  have hCoord(s:Fin δ):(J s).1≠(K s).1:=by
    intro he
    exact hDis s s (Prod.ext he (hSame s))
  refine ⟨t,?_,?_,?_,hChar⟩
  · intro j i k he
    rcases hChar (j,i) (j,k) he with h|h|h
    · exact congrArg Prod.snd h
    · obtain ⟨s,hs,ht⟩:=h
      have hj:j=(J s).1:=congrArg (fun p:Fin l×Fin (q-1)=>p.1) hs
      have hk:j=(K s).1:=congrArg (fun p:Fin l×Fin (q-1)=>p.1) ht
      exact (hCoord s (hj.symm.trans hk)).elim
    · obtain ⟨s,hs,ht⟩:=h
      have hj:j=(J s).1:=congrArg (fun p:Fin l×Fin (q-1)=>p.1) ht
      have hk:j=(K s).1:=congrArg (fun p:Fin l×Fin (q-1)=>p.1) hs
      exact (hCoord s (hj.symm.trans hk)).elim
  · intro j i
    exact huS _
  · intro s
    unfold t
    rw [Prod.mk.eta,Prod.mk.eta,paired_collapse_donor1550 J K hDis,paired_collapse_partner1550]

#print axioms paired_left_root_values1550
end
end RectangularH3.Four.V24
