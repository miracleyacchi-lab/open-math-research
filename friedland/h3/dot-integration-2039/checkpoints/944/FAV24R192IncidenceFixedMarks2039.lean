import FAV24IncidenceFixedMarksV6ExactTypeV2_2039
import FAV24R192IncidenceReceiverArithmetic2039
import FAV24R192IncidenceOrdinaryArithmetic2039
open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S.R192Incidence2039
noncomputable section
abbrev Fixed (g:Fin 13):=
 Fin (m g)⊕(Σi:{i:Fin 13//i∈incoming g},Fin (m i.val))

theorem fixed_card (g:Fin 13):Fintype.card (Fixed g)=T g:=by
 classical
 rw [Fintype.card_sum,Fintype.card_sigma]
 simp only [Fintype.card_fin,T]
 rw [Finset.sum_coe_sort (incoming g) m]

def fixedLabel (g:Fin 13):Fixed g↪Fin 192 := by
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

def fixedMarks (g:Fin 13):Fin (T g)↪Fin 192 :=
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
end RectangularH3.FA2039S.R192Incidence2039
