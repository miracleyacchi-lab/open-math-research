import FAV24IncidenceMomentLocalYV4_2039
import FAV24IncidenceReceiverFromMarksV3_2039
import FAV24R219IncidenceReceiverArithmeticV3_2039
import FAV24R219IncidenceOrdinaryArithmeticV2_2039
open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r k:Nat} (P:IncPlan a b r)

def incOwnerMarks (i:Fin a):Fin (P.M i)↪Fin r where
 toFun:=incPoint P i
 inj':=by
   intro x y h
   have he:=P.labels.injective h
   exact Fin.ext (congrArg (fun z:Σi:Fin a,Fin (P.M i)=>z.2.val) he)

def incSubsetMarks (S:Finset (Fin a)) :
 (Σi:{i:Fin a//i∈S},Fin (P.M i.val))↪Fin r where
 toFun x:=incPoint P x.1.val x.2
 inj':=by
   intro x y h
   rcases x with ⟨x,u⟩
   rcases y with ⟨y,v⟩
   have he:P.labels ⟨x.val,u⟩=P.labels ⟨y.val,v⟩:=h
   have hz:=P.labels.injective he
   have hxy:x=y:=Subtype.ext (congrArg Sigma.fst hz)
   subst y
   have huv:u=v:=Fin.ext (congrArg (fun z:Σi:Fin a,Fin (P.M i)=>z.2.val) hz)
   subst v
   rfl

@[simp] theorem incOwnerMarks_owner (i:Fin a) (j:Fin (P.M i)):
 incOwner P (incOwnerMarks P i j)=i:=incOwner_incPoint P i j
@[simp] theorem incSubsetMarks_owner (S:Finset (Fin a)) (x:Σi:{i:Fin a//i∈S},Fin (P.M i.val)):
 incOwner P (incSubsetMarks P S x)=x.1.val:=incOwner_incPoint P x.1.val x.2

theorem incPlainLocalY
 (g:Fin a) (p0:Fin k) (hgMass:P.M g+k=b)
 (O:Finset (Fin a)) (away:∀h∈O,h≠g)
 (color:(Σh:{h:Fin a//h∈O},Fin (P.M h.val))→Fin k) :
 ∃Y:Fin r→Fin b→ℂ,∃eB:Fin k↪Fin b,
    (∀u:Fin b,u∉Set.range eB→∃h:Fin (P.M g),Y (incPoint P g h)=Packet.axis u) ∧
    (∀x:(Σh:{h:Fin a//h∈O},Fin (P.M h.val)),∀j:Fin k,
       Y (incPoint P x.1.val x.2) (eB j)=if color x=j then 1 else 0) := by
 classical
 let eB:Fin k↪Fin b:=Fin.castLEEmb (show k≤b by omega)
 obtain ⟨U,hU⟩:=incOwnCoordinateRows eB hgMass
 let YA (p:Σh:Fin a,Fin (P.M h)):Fin b→ℂ:=
   if he:p.1=g then U (Fin.cast (congrArg P.M he) p.2)
   else if ho:p.1∈O then Packet.axis (eB (color ⟨⟨p.1,ho⟩,p.2⟩))
   else Packet.axis (eB p0)
 let Y:Fin r→Fin b→ℂ:=fun t=>YA (P.labels.symm t)
 refine ⟨Y,eB,?_,?_⟩
 · intro u hu
   obtain ⟨h,hh⟩:=hU u hu
   refine ⟨h,?_⟩
   change YA (P.labels.symm (P.labels ⟨g,h⟩))=_
   rw [P.labels.symm_apply_apply]
   simpa [YA] using hh
 · intro x j
   rcases x with ⟨h,u⟩
   have hn:h.val≠g:=away h.val h.property
   change YA (P.labels.symm (P.labels ⟨h.val,u⟩)) (eB j)=_
   rw [P.labels.symm_apply_apply]
   simp only [YA,dif_neg hn,dif_pos h.property]
   by_cases he:color ⟨h,u⟩=j
   · simp [Packet.axis,he]
   · have hne:eB (color ⟨h,u⟩)≠eB j:=fun h=>he (eB.injective h)
     simp [Packet.axis,he,hne]

#print axioms incOwnerMarks
#print axioms incSubsetMarks
#print axioms incPlainLocalY
end
end RectangularH3.FA2039S

namespace RectangularH3.FA2039S.R219Incidence2039
noncomputable section
abbrev Fixed (g:Fin 13):=
 Fin (m g)⊕(Σi:{i:Fin 13//i∈incoming g},Fin (m i.val))

theorem fixed_card (g:Fin 13):Fintype.card (Fixed g)=T g:=by
 classical
 rw [Fintype.card_sum,Fintype.card_sigma]
 simp only [Fintype.card_fin,T]
 rw [Finset.sum_coe_sort (incoming g) m]

def fixedLabel (g:Fin 13):Fixed g↪Fin 219 := by
 classical
 let own:=incOwnerMarks plan g
 let inc:=incSubsetMarks plan (incoming g)
 have apart:∀x:(Σi:{i:Fin 13//i∈incoming g},Fin (m i.val)),∀h:Fin (m g),inc x≠own h:=by
   intro x h he
   have eq:x.1.val=g:=by
     have hh:=congrArg (incOwner plan) he
     change incOwner plan (incPoint plan x.1.val x.2)=incOwner plan (incPoint plan g h) at hh
     exact (incOwner_incPoint plan x.1.val x.2).symm.trans (hh.trans (incOwner_incPoint plan g h))
   have hmem:g∈full x.1.val:=(Finset.mem_filter.mp x.1.property).2
   exact no_self g (by simpa [eq] using hmem)
 exact combinedPlaced2039 own inc apart

def fixedIndex (g:Fin 13):Fin (T g)≃Fixed g:=by
 classical
 exact Fintype.equivOfCardEq (by rw [Fintype.card_fin,fixed_card])

def fixedMarks (g:Fin 13):Fin (T g)↪Fin 219 :=
 (fixedIndex g).toEmbedding.trans (fixedLabel g)

theorem fixedMarks_provenance (g:Fin 13) (j:Fin (T g)):
   (∃h:Fin (m g),fixedMarks g j=incPoint plan g h) ∨
   (∃i:Fin 13,∃h:Fin (m i),g∈full i ∧ fixedMarks g j=incPoint plan i h) := by
 classical
 rcases hx:fixedIndex g j with u|x
 · refine Or.inl ⟨u,?_⟩
   calc
     fixedMarks g j = fixedLabel g (fixedIndex g j) := rfl
     _ = fixedLabel g (.inl u) := congrArg (fixedLabel g) hx
     _ = incPoint plan g u := rfl
 · refine Or.inr ⟨x.1.val,x.2,(Finset.mem_filter.mp x.1.property).2,?_⟩
   calc
     fixedMarks g j = fixedLabel g (fixedIndex g j) := rfl
     _ = fixedLabel g (.inr x) := congrArg (fixedLabel g) hx
     _ = incPoint plan x.1.val x.2 := rfl

theorem ordinary_away (g:Fin 13) (h:OrdI g):
 h.val≠g ∧ g∉full h.val ∧ h.val∉sp g:=(Finset.mem_filter.mp h.property).2

theorem ordinary_fixed_apart (g:Fin 13)
 (x:Σh:OrdI g,Fin (m h.val)) (j:Fin (T g)):
 incSubsetMarks plan (ordinary g) x≠fixedMarks g j:=by
 intro he
 rcases fixedMarks_provenance g j with h|h
 · obtain ⟨u,hu⟩:=h
   have ho:x.1.val=g:=by
     have hh:=congrArg (incOwner plan) (he.trans hu)
     change incOwner plan (incPoint plan x.1.val x.2)=incOwner plan (incPoint plan g u) at hh
     exact (incOwner_incPoint plan x.1.val x.2).symm.trans (hh.trans (incOwner_incPoint plan g u))
   exact (ordinary_away g x.1).1 ho
 · obtain ⟨i,u,hi,hu⟩:=h
   have ho:x.1.val=i:=by
     have hh:=congrArg (incOwner plan) (he.trans hu)
     change incOwner plan (incPoint plan x.1.val x.2)=incOwner plan (incPoint plan i u) at hh
     exact (incOwner_incPoint plan x.1.val x.2).symm.trans (hh.trans (incOwner_incPoint plan i u))
   exact (ordinary_away g x.1).2.1 (by simpa [ho] using hi)

theorem special_fixed_apart (g i:Fin 13) (hi:i∈sp g) (hmark:Fin (m i)) (j:Fin (T g)):
 incOwnerMarks plan i hmark≠fixedMarks g j:=by
 have hd:0<d i:=(Finset.mem_filter.mp hi).2.1
 have hg:special i=g:=(Finset.mem_filter.mp hi).2.2
 have haway:=special_away i hd
 intro he
 rcases fixedMarks_provenance g j with h|h
 · obtain ⟨u,hu⟩:=h
   have heq:i=g:=by
     have hh:=congrArg (incOwner plan) (he.trans hu)
     change incOwner plan (incPoint plan i hmark)=incOwner plan (incPoint plan g u) at hh
     exact (incOwner_incPoint plan i hmark).symm.trans (hh.trans (incOwner_incPoint plan g u))
   exact haway.1 (hg.trans heq.symm)
 · obtain ⟨k,u,hk,hu⟩:=h
   have heq:i=k:=by
     have hh:=congrArg (incOwner plan) (he.trans hu)
     change incOwner plan (incPoint plan i hmark)=incOwner plan (incPoint plan k u) at hh
     exact (incOwner_incPoint plan i hmark).symm.trans (hh.trans (incOwner_incPoint plan k u))
   have hgi:g∈full i:=by rw [heq];exact hk
   exact haway.2 (by rw [hg];exact hgi)

theorem ordinary_special_apart (g i:Fin 13) (hi:i∈sp g)
 (x:Σh:OrdI g,Fin (m h.val)) (j:Fin (m i)):
 incSubsetMarks plan (ordinary g) x≠incOwnerMarks plan i j:=by
 intro he
 have heq:x.1.val=i:=by
   have hh:=congrArg (incOwner plan) he
   change incOwner plan (incPoint plan x.1.val x.2)=incOwner plan (incPoint plan i j) at hh
   exact (incOwner_incPoint plan x.1.val x.2).symm.trans (hh.trans (incOwner_incPoint plan i j))
 exact (ordinary_away g x.1).2.2 (by simpa [heq] using hi)

#print axioms fixedMarks_provenance
#print axioms ordinary_fixed_apart
#print axioms special_fixed_apart
#print axioms ordinary_special_apart
end
end RectangularH3.FA2039S.R219Incidence2039
