import FAV24IncidenceSupportV2_2039
import FAV24ReceiverBlocks2039
open RectangularH3 Matrix MvPolynomial
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : Nat} (P:IncPlan a b r)
abbrev IncVar (b c r:Nat):= (Fin r×Fin b)⊕(Fin r×Fin c)
def incYEval (u:IncVar b c r→ℂ) : Fin r→Fin b→ℂ := fun i k=>u (.inl (i,k))
def incZEval (u:IncVar b c r→ℂ) : Fin r→Fin c→ℂ := fun i k=>u (.inr (i,k))
def incEvalPoint (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ) : IncVar b c r→ℂ :=
 Sum.elim (fun q=>Y q.1 q.2) (fun q=>Z q.1 q.2)

theorem grid_of_incidence_polyTransport
 (T:Matrix (TensorIndex a b c) ((ArmIndex a b c r⊕IncF P)⊕IncK P)
   (MvPolynomial (IncVar b c r) ℂ))
 (p:∀i:Fin a,Fin (P.M i)→MvPolynomial (IncVar b c r) ℂ)
 (readT:∀u,T.map (eval u)=incIdeal P (incYEval u) (incZEval u))
 (readDet:∀u i j,eval u (p i j)=(incLocalA P (incYEval u) i j).det)
 (detWitness:∀i j,∃Y:Fin r→Fin b→ℂ,(incLocalA P Y i j).det≠0)
 (localFill:∀g,∃Y:Fin r→Fin b→ℂ,∃Z:Fin r→Fin c→ℂ,
   Function.Surjective (receiverBlock2039 (incIdeal P Y Z) (incIdealTag P) g).mulVec) :
 GridSpan a b c r := by
 classical
 have gen (g:Fin a) : Contact.Generic (fun u:IncVar b c r→ℂ=>
     Function.Surjective ((receiverBlock2039 T (incIdealTag P) g).map (eval u)).mulVec) := by
   obtain ⟨Y,Z,h⟩:=localFill g
   refine Contact.generic_surjective _ ⟨incEvalPoint Y Z,?_⟩
   rw [receiverBlockMap2039,readT]
   exact h
 have detGen (e:Σi:Fin a,Fin (P.M i)) : Contact.Generic (fun u:IncVar b c r→ℂ=>eval u (p e.1 e.2)≠0) := by
   refine ⟨p e.1 e.2,?_,fun _ h=>h⟩
   intro hz
   obtain ⟨Y,hY⟩:=detWitness e.1 e.2
   have hr:=readDet (incEvalPoint Y (fun _ _=>0)) e.1 e.2
   rw [hz,map_zero] at hr
   exact hY hr.symm
 obtain ⟨u,hblocks,hdets⟩:=((Contact.generic_forall gen).and (Contact.generic_forall detGen)).nonempty
 refine grid_of_incidence_common P (incYEval u) (incZEval u) ?_ ?_
 · intro i j
   have h:=hdets (⟨i,j⟩:Σi:Fin a,Fin (P.M i))
   rw [readDet u i j] at h
   exact h
 · refine surj_of_receiver_blocks2039 (incIdeal P (incYEval u) (incZEval u))
     (incIdealTag P) (incIdeal_support P (incYEval u) (incZEval u)) ?_
   intro g
   have hg:=hblocks g
   rw [receiverBlockMap2039,readT] at hg
   exact hg

#print axioms grid_of_incidence_polyTransport
end
end RectangularH3.FA2039S
