import FAV24IncidenceColumnReadsV5_2039
import FAV24PacketIndices2039
open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b r : Nat} (P : IncPlan a b r)

abbrev IncDFull (i:Fin a) := {g:Fin a//g∈P.full i}
def incDPivot (i:Fin a) (j:Fin (P.M i)) (t:Fin (P.f i)) : Fin (P.M i) :=
 ((P.split i j) (.inl t)).val
theorem incDPivot_injective (i:Fin a) (j:Fin (P.M i)) :
 Function.Injective (incDPivot P i j) := by
 intro u v h
 exact Sum.inl.inj ((P.split i j).injective (Subtype.ext h))
theorem incDPivot_ne (i:Fin a) (j:Fin (P.M i)) (t:Fin (P.f i)) :
 incDPivot P i j t≠j := ((P.split i j) (.inl t)).property

structure IncDetCoord (P:IncPlan a b r) (i:Fin a) (j:Fin (P.M i)) where
 source : Fin (P.M i)↪Fin b
 target : Fin (P.f i)→IncDFull P i
 own : ∀g:IncDFull P i,Fin (P.M g.val)↪Fin b
 ownEval : ∀g u,own g u≠source j
 ownPivot : ∀t u,own (target t) u≠source (incDPivot P i j t)

def incDetYAt {i:Fin a} {j:Fin (P.M i)} (D:IncDetCoord P i j)
 (p:Σs:Fin a,Fin (P.M s)) (k:Fin b) : ℂ :=
 if hs:p.1=i then
   if k=D.source (Fin.cast (congrArg P.M hs) p.2) then 1 else 0
 else if hg:p.1∈P.full i then
   if k=D.own ⟨p.1,hg⟩ p.2 then 1 else 0
 else 0
def incDetY {i:Fin a} {j:Fin (P.M i)} (D:IncDetCoord P i j) (t:Fin r) (k:Fin b) : ℂ :=
 incDetYAt P D (P.labels.symm t) k

theorem incDetY_source {i:Fin a} {j:Fin (P.M i)} (D:IncDetCoord P i j)
 (h:Fin (P.M i)) (k:Fin b) :
 incDetY P D (incPoint P i h) k=if k=D.source h then 1 else 0 := by
 classical
 unfold incDetY incPoint
 rw [P.labels.symm_apply_apply]
 simp [incDetYAt]

theorem incDetY_full {i:Fin a} {j:Fin (P.M i)} (D:IncDetCoord P i j)
 (g:IncDFull P i) (u:Fin (P.M g.val)) (k:Fin b) :
 incDetY P D (incPoint P g.val u) k=if k=D.own g u then 1 else 0 := by
 classical
 have hn:g.val≠i := by
   intro he
   exact P.noSelf i (by simpa [he] using g.property)
 unfold incDetY incPoint
 rw [P.labels.symm_apply_apply]
 simp [incDetYAt,hn,g.property]

/-- Arithmetic/coordinate construction of all retained/complement rows.
 No geometric assumptions beyond actual source/recipient counts. -/
theorem incDetCoord_exists (i:Fin a) (j:Fin (P.M i))
 (hi:P.M i≤b) (hg:∀g:IncDFull P i,P.M g.val<b)
 (hpart:Fintype.card (Σg:IncDFull P i,Fin (b-P.M g.val-1))=P.f i) :
 Nonempty (IncDetCoord P i j) := by
 classical
 let src:Fin (P.M i)↪Fin b:=Fin.castLEEmb hi
 let e:Fin (P.f i)≃(Σg:IncDFull P i,Fin (b-P.M g.val-1)) :=
   Fintype.equivOfCardEq (by rw [Fintype.card_fin];exact hpart.symm)
 let pc:Fin (P.f i)→Fin b:=fun t=>src (incDPivot P i j t)
 have pcInj:Function.Injective pc := src.injective.comp (incDPivot_injective P i j)
 have pcNe(t:Fin (P.f i)):pc t≠src j := fun he=>incDPivot_ne P i j t (src.injective he)
 let raw (g:IncDFull P i) : Unit⊕Fin (b-P.M g.val-1)→Fin b :=
   Sum.elim (fun _=>src j) (fun k=>pc (e.symm ⟨g,k⟩))
 have rawInj (g:IncDFull P i) : Function.Injective (raw g) := by
   intro x y h
   rcases x with xx|x <;> rcases y with yy|y
   · cases xx;cases yy;rfl
   · exact False.elim (pcNe (e.symm ⟨g,y⟩) h.symm)
   · exact False.elim (pcNe (e.symm ⟨g,x⟩) h)
   · have he : (⟨g,x⟩:Σg:IncDFull P i,Fin (b-P.M g.val-1))=⟨g,y⟩ :=
       e.symm.injective (pcInj h)
     exact congrArg Sum.inr (Fin.ext (congrArg
       (fun z:Σg:IncDFull P i,Fin (b-P.M g.val-1)=>z.2.val) he))
 let eK (g:IncDFull P i) : Fin (b-P.M g.val)≃Unit⊕Fin (b-P.M g.val-1) :=
   Fintype.equivOfCardEq (by
     have h:=hg g
     simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_unit]
     omega)
 let sel(g:IncDFull P i) : Fin (b-P.M g.val)↪Fin b :=
   (eK g).toEmbedding.trans ⟨raw g,rawInj g⟩
 have hext(g:IncDFull P i):
     ∃E:Fin (P.M g.val)⊕Fin (b-P.M g.val)≃Fin b,
       ∀v,E (.inr v)=sel g v := by
   apply extend_selection2039 ?_ (sel g)
   have h:=hg g
   omega
 choose E hE using hext
 let own(g:IncDFull P i) : Fin (P.M g.val)↪Fin b :=
   ⟨fun u=>E g (.inl u),fun _ _ hu=>Sum.inl.inj ((E g).injective hu)⟩
 refine ⟨⟨src,fun t=>(e t).1,own,?_,?_⟩⟩
 · intro g u hu
   let v:Fin (b-P.M g.val):=(eK g).symm (.inl ())
   have hv : sel g v=src j := by
     change raw g (eK g v)=src j
     rw [show eK g v=.inl () from (eK g).apply_symm_apply _]
     rfl
   have hv' : E g (.inr v)=src j := (hE g v).trans hv
   have bad := (E g).injective (hu.trans hv'.symm)
   cases bad
 · intro t u hu
   let g:IncDFull P i:=(e t).1
   let v:Fin (b-P.M g.val):=(eK g).symm (.inr (e t).2)
   have hv:sel g v=pc t := by
     change raw g (eK g v)=pc t
     rw [show eK g v=.inr (e t).2 from (eK g).apply_symm_apply _]
     change pc (e.symm (e t))=pc t
     rw [e.symm_apply_apply]
   have hv':E g (.inr v)=pc t := (hE g v).trans hv
   have bad: Sum.inl u=Sum.inr v := (E g).injective (hu.trans hv'.symm)
   cases bad

/-- Exact actual A-row read in the coordinate chart. The pivot equivalence
is the accepted physical column equivalence, not a different matrix. -/
theorem incDetRow {i:Fin a} {j:Fin (P.M i)} (D:IncDetCoord P i j)
 (x:IncRows P i→ℂ) (g:IncDFull P i) (k:Fin b) :
 (incLocalA P (incDetY P D) i j).mulVec x ⟨g,k⟩ =
 (∑t:Fin (P.f i),(if k=D.source (incDPivot P i j t) then 1 else 0)*x (P.piv i (.inl t))) +
  ((if k=D.source j then 1 else 0)*x (P.piv i (.inr ⟨g,.inl ()⟩)) +
    ∑u:Fin (P.M g.val),(if k=D.own g u then 1 else 0)*x (P.piv i (.inr ⟨g,.inr u⟩))) := by
 classical
 let A:=incLocalA P (incDetY P D) i j
 have hgroup :
     (∑h:IncDFull P i,∑v:Unit⊕Fin (P.M h.val),
       A ⟨g,k⟩ (P.piv i (.inr ⟨h,v⟩))*x (P.piv i (.inr ⟨h,v⟩))) =
     ∑v:Unit⊕Fin (P.M g.val),A ⟨g,k⟩ (P.piv i (.inr ⟨g,v⟩))*x (P.piv i (.inr ⟨g,v⟩)) := by
   refine Finset.sum_eq_single g ?_ ?_
   · intro h _ hne
     apply Finset.sum_eq_zero
     intro v _
     have hn:g≠h := Ne.symm hne
     rcases v with uu|u
     · cases uu
       simp [A,incLocalA,hn]
     · simp [A,incLocalA,hn]
   · simp
 change (∑col:IncRows P i,A ⟨g,k⟩ col*x col)=_
 rw [←Equiv.sum_comp (P.piv i) (fun col=>A ⟨g,k⟩ col*x col)]
 rw [Fintype.sum_sum_type,Fintype.sum_sigma,hgroup,Fintype.sum_sum_type]
 simp [A,incLocalA,incDPivot,incDetY_source,incDetY_full] <;>
   (apply Finset.sum_congr rfl
    intro t _
    by_cases he:k=D.source ((P.split i j) (.inl t)).val <;> simp [he])

/-- The triangular actual coordinate row reads force zero kernel. -/
theorem incDetCoord_nonzero {i:Fin a} {j:Fin (P.M i)} (D:IncDetCoord P i j) :
 (incLocalA P (incDetY P D) i j).det≠0 := by
 classical
 let A:=incLocalA P (incDetY P D) i j
 have pInj:Function.Injective (fun t:Fin (P.f i)=>D.source (incDPivot P i j t)) :=
   D.source.injective.comp (incDPivot_injective P i j)
 have pNe(t:Fin (P.f i)):D.source (incDPivot P i j t)≠D.source j :=
   fun e=>incDPivot_ne P i j t (D.source.injective e)
 have ker (x:IncRows P i→ℂ) (hx:A.mulVec x=0) : x=0 := by
   have pair0(t:Fin (P.f i)):x (P.piv i (.inl t))=0 := by
     have he:=congrFun hx ⟨D.target t,D.source (incDPivot P i j t)⟩
     change (incLocalA P (incDetY P D) i j).mulVec x
       ⟨D.target t,D.source (incDPivot P i j t)⟩=0 at he
     rw [incDetRow P D] at he
     have hp :
         (∑s:Fin (P.f i),(if D.source (incDPivot P i j t)=D.source (incDPivot P i j s) then 1 else 0)*x (P.piv i (.inl s)))=
         x (P.piv i (.inl t)) := by
       rw [Finset.sum_eq_single t]
       · simp
       · intro s _ hs
         have hn:D.source (incDPivot P i j t)≠D.source (incDPivot P i j s) :=
           fun eq=>hs ((pInj eq).symm)
         simp [hn]
       · simp
     have hu :
         (∑u:Fin (P.M (D.target t).val),
           (if D.source (incDPivot P i j t)=D.own (D.target t) u then 1 else 0)*
              x (P.piv i (.inr ⟨D.target t,.inr u⟩)))=0 := by
       apply Finset.sum_eq_zero
       intro u _
       simp [Ne.symm (D.ownPivot t u)]
     rw [hp,hu] at he
     simpa [pNe t] using he
   have ord0(g:IncDFull P i):x (P.piv i (.inr ⟨g,.inl ()⟩))=0 := by
     have he:=congrFun hx ⟨g,D.source j⟩
     change (incLocalA P (incDetY P D) i j).mulVec x ⟨g,D.source j⟩=0 at he
     rw [incDetRow P D] at he
     have hu :
        (∑u:Fin (P.M g.val),(if D.source j=D.own g u then 1 else 0)*
            x (P.piv i (.inr ⟨g,.inr u⟩)))=0 := by
       apply Finset.sum_eq_zero
       intro u _
       simp [Ne.symm (D.ownEval g u)]
     rw [hu] at he
     simpa [pair0] using he
   have own0(g:IncDFull P i)(u:Fin (P.M g.val)):x (P.piv i (.inr ⟨g,.inr u⟩))=0 := by
     have he:=congrFun hx ⟨g,D.own g u⟩
     change (incLocalA P (incDetY P D) i j).mulVec x ⟨g,D.own g u⟩=0 at he
     rw [incDetRow P D] at he
     have hu :
         (∑v:Fin (P.M g.val),(if D.own g u=D.own g v then 1 else 0)*
           x (P.piv i (.inr ⟨g,.inr v⟩)))=x (P.piv i (.inr ⟨g,.inr u⟩)) := by
       rw [Finset.sum_eq_single u]
       · simp
       · intro v _ hv
         have hn:D.own g u≠D.own g v := fun eq=>hv (((D.own g).injective eq).symm)
         simp [hn]
       · simp
     rw [hu] at he
     simpa [pair0,ord0] using he
   funext k
   change x k=0
   rw [←(P.piv i).apply_symm_apply k]
   rcases (P.piv i).symm k with t|⟨g,tag⟩
   · exact pair0 t
   · rcases tag with uu|u
     · cases uu
       exact ord0 g
     · exact own0 g u
 have hinj:Function.Injective A.mulVec := by
   intro x y he
   have hz:A.mulVec (x-y)=0 := by rw [Matrix.mulVec_sub,he,sub_self]
   have hz':=ker (x-y) hz
   exact sub_eq_zero.mp hz'
 exact ((Matrix.isUnit_iff_isUnit_det A).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero

theorem incDetWitness_coord (hm:∀i:Fin a,P.M i≤b)
 (hk:∀i:Fin a,P.M i<b)
 (hpart:∀i:Fin a,Fintype.card (Σg:IncDFull P i,Fin (b-P.M g.val-1))=P.f i) :
 ∀i j,∃Y:Fin r→Fin b→ℂ,(incLocalA P Y i j).det≠0 := by
 intro i j
 obtain ⟨D⟩:=incDetCoord_exists P i j (hm i) (fun g=>hk g.val) (hpart i)
 exact ⟨incDetY P D,incDetCoord_nonzero P D⟩

#print axioms incDetCoord_exists
#print axioms incDetRow
#print axioms incDetCoord_nonzero
#print axioms incDetWitness_coord
end
end RectangularH3.FA2039S
