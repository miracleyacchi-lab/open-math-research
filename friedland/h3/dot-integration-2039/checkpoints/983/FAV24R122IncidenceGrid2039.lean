import FAV24IncidencePlanV2_2039
import FAV24IncidenceOrdinarySeats2039
import FAV24IncidenceDetWitnessCoordV3_2039
import FAV24IncidenceFixedMarksV6ExactTypeV2_2039
import FAV24IncidenceMomentLocalYV4_2039
import FAV24IncidenceReceiverFromMarksV3_2039
import FAV24IncidencePolyConstructV2_2039
open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
namespace R122Incidence2039
def m : Fin 13 → Nat := fun i => #[8,8,8,9,9,9,10,10,10,10,10,10,11][i.val]!
def full (i : Fin 13) : Finset (Fin 13) :=
  let data : Array (List (Fin 13)) :=
    #[[6,7,8],[0,10],[1,11],[8,9],[5,6,9],[1,4],[1,2],[0,1],[0,2],[3,4,7],[2,3,11],[3,5,10],[0,4,5]]
  (data[i.val]!).toFinset
def next (i : Fin 13) : Fin 13 := (#[6,0,1,8,5,1,1,0,0,3,2,3,0] : Array (Fin 13))[i.val]!
def special (i : Fin 13) : Fin 13 := (#[1,11,7,2,10,9,5,3,4,8,0,6,0] : Array (Fin 13))[i.val]!
def d (i : Fin 13) : Nat := #[1,1,1,4,1,1,1,1,1,1,0,1,0][i.val]!
def f (i : Fin 13) : Nat := m i-1-d i
theorem next_mem : ∀ i, next i ∈ full i := by decide +kernel
theorem no_self : ∀ i, i ∉ full i := by decide +kernel
theorem special_away : ∀ i, 0 < d i → special i ≠ i ∧ special i ∉ full i := by decide +kernel
theorem labels_card : Fintype.card (Σ i : Fin 13, Fin (m i)) = Fintype.card (Fin 122) := by
  simp only [Fintype.card_sigma,Fintype.card_fin]
  decide +kernel
theorem split_card (i : Fin 13) (j : Fin (m i)) :
    Fintype.card (Fin (f i) ⊕ Fin (d i)) = Fintype.card {h : Fin (m i) // h ≠ j} := by
  revert j
  fin_cases i <;> decide +kernel
theorem piv_card (i : Fin 13) :
    Fintype.card (Fin (f i) ⊕ (Σ g : {g : Fin 13 // g ∈ full i}, Unit ⊕ Fin (m g.val))) =
      Fintype.card (Σ _g : {g : Fin 13 // g ∈ full i}, Fin 13) := by
  fin_cases i <;> decide +kernel
noncomputable def plan : IncPlan 13 13 122 where
  M := m
  labels := Fintype.equivOfCardEq labels_card
  full := full
  next := next
  nextMem := next_mem
  noSelf := no_self
  special := special
  d := d
  f := f
  spAway := special_away
  split := fun i j=>Fintype.equivOfCardEq (split_card i j)
  piv := fun i=>Fintype.equivOfCardEq (piv_card i)
#print axioms next_mem
#print axioms no_self
#print axioms special_away
#print axioms labels_card
#print axioms split_card
#print axioms piv_card
#print axioms plan
end R122Incidence2039
end RectangularH3.FA2039S


open scoped BigOperators
namespace RectangularH3.FA2039S.R122Incidence2039
def K (g : Fin 13) : Nat := 13 - m g
def incoming (g : Fin 13) : Finset (Fin 13) := Finset.univ.filter (fun i => g ∈ full i)
def sp (g : Fin 13) : Finset (Fin 13) := Finset.univ.filter (fun i => 0 < d i ∧ special i=g)
def ordinary (g : Fin 13) : Finset (Fin 13) := Finset.univ.filter (fun i => i≠g ∧ g∉full i ∧ i∉sp g)
def T (g : Fin 13) : Nat := m g + ∑ i ∈ incoming g, m i
def ell (g : Fin 13) : Nat := 62 - T g
def specialM (g : Fin 13) : Nat := ∑ i ∈ sp g, m i
def d0 (g : Fin 13) : Nat := ∑ i ∈ sp g, d i
def need (g : Fin 13) : Nat := K g * ell g - (d0 g + 1)*specialM g
def avail (g : Fin 13) : Nat := ∑ i ∈ ordinary g, m i
theorem receiverGate : ∀ g : Fin 13,
    (sp g).card ≤ 1 ∧ T g ≤ 62 ∧ specialM g ≤ ell g ∧
    (∀ i ∈ ordinary g, K g ≤ m i) ∧
    (∀ i ∈ sp g, d i+1 ≤ K g ∧ K g-d i-1 ≤ f i ∧ K g-d i ≤ K i) ∧
    need g ≤ avail g ∧
    ((ordinary g).card ≤ ell g-specialM g ∨
      (0 < specialM g ∧ ell g-specialM g+1=(ordinary g).card ∧ need g+d0 g+1≤avail g)) := by
  decide +kernel
theorem incomingBudget : ∀ i : Fin 13,
    (∑ g ∈ full i, (K g - 1))+d i=m i-1 := by decide +kernel
theorem sourceDims : ∀ i : Fin 13, 0 < m i ∧ m i ≤ 13 ∧ m i + K i=13 := by decide +kernel
#print axioms receiverGate
#print axioms incomingBudget
#print axioms sourceDims
end RectangularH3.FA2039S.R122Incidence2039


open scoped BigOperators
namespace RectangularH3.FA2039S.R122Incidence2039

theorem full_le_four : ∀i:Fin 13,(full i).card≤4 := by decide +kernel
theorem free_at_least_four : ∀g:Fin 13,4≤ell g-specialM g := by decide +kernel
theorem positiveK : ∀g:Fin 13,0<K g := by decide +kernel
theorem smallK_all : ∀g h:Fin 13,K g≤m h := by decide +kernel

abbrev OrdI (g:Fin 13):= {i:Fin 13//i∈ordinary g}
abbrev PinnedI (g i:Fin 13):= {h:OrdI g//h.val∈full i}

theorem pinned_card (g i:Fin 13):Fintype.card (PinnedI g i)≤ell g-specialM g := by
 classical
 let emb:PinnedI g i↪{h:Fin 13//h∈full i}:=
    ⟨fun h=>⟨h.val.val,h.property⟩,by
      intro x y h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z:{h:Fin 13//h∈full i}=>z.val) h⟩
 have h:=Fintype.card_le_of_injective emb emb.injective
 -- Fintype.card_coe is the standard Finset-subtype cardinal lemma.
 have h' : Fintype.card (PinnedI g i)≤(full i).card:=by
   simpa using h
 exact le_trans h' (le_trans (full_le_four i) (free_at_least_four g))

theorem avail_card (g:Fin 13) :
 Fintype.card (Σi:OrdI g,Fin (m i.val))=avail g := by
 classical
 rw [Fintype.card_sigma]
 simp only [Fintype.card_fin]
 exact Finset.sum_coe_sort (ordinary g) m

#print axioms full_le_four
#print axioms free_at_least_four
#print axioms positiveK
#print axioms smallK_all
#print axioms pinned_card
#print axioms avail_card
end RectangularH3.FA2039S.R122Incidence2039


open RectangularH3
open scoped BigOperators
namespace RectangularH3.FA2039S.R122Incidence2039
private theorem m_lt_13 : ∀i:Fin 13,m i<13 := by decide +kernel
private theorem pivot_partition (i:Fin 13) :
 Fintype.card (Σg:IncDFull plan i,Fin (13-plan.M g.val-1))=plan.f i := by
 classical
 change Fintype.card (Σg:{g:Fin 13//g∈full i},Fin (13-m g.val-1))=f i
 rw [Fintype.card_sigma]
 simp only [Fintype.card_fin]
 change (∑g:(full i), (K g.val-1))=f i
 have hs : (∑g:(full i), (K g.val-1))=∑g∈full i,(K g-1) :=
   Finset.sum_coe_sort (full i) (fun g:Fin 13=>K g-1)
 rw [hs]
 have hb:=incomingBudget i
 unfold f
 omega

theorem detWitness : ∀i j,∃Y:Fin 122→Fin 13→ℂ,(incLocalA plan Y i j).det≠0 :=
 incDetWitness_coord plan (fun i=>(sourceDims i).2.1) m_lt_13 pivot_partition
#print axioms detWitness
end RectangularH3.FA2039S.R122Incidence2039


namespace RectangularH3.FA2039S.R122Incidence2039
noncomputable section
abbrev Fixed (g:Fin 13):=
 Fin (m g)⊕(Σi:{i:Fin 13//i∈incoming g},Fin (m i.val))

theorem fixed_card (g:Fin 13):Fintype.card (Fixed g)=T g:=by
 classical
 rw [Fintype.card_sum,Fintype.card_sigma]
 simp only [Fintype.card_fin,T]
 rw [Finset.sum_coe_sort (incoming g) m]

def fixedLabel (g:Fin 13):Fixed g↪Fin 122 := by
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

def fixedMarks (g:Fin 13):Fin (T g)↪Fin 122 :=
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
end RectangularH3.FA2039S.R122Incidence2039


open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S.R122Incidence2039
noncomputable section
set_option maxHeartbeats 1500000

-- Small literal owner arithmetic, no rank or matrix decide.
private theorem sourceMass : ∀i:Fin 13,f i+d i+1=m i := by decide +kernel
private theorem specialSums : ∀g i:Fin 13,i∈sp g→specialM g=m i ∧ d0 g=d i := by decide +kernel

private theorem moment_partition (i:Fin 13) :
 Fintype.card (Σh:IncDFull plan i,Fin (13-plan.M h.val-1))=plan.f i:=by
 classical
 change Fintype.card (Σg:{g:Fin 13//g∈full i},Fin (13-m g.val-1))=f i
 rw [Fintype.card_sigma]
 simp only [Fintype.card_fin]
 change (∑g:(full i), (K g.val-1))=f i
 rw [Finset.sum_coe_sort (full i) (fun g:Fin 13=>K g-1)]
 have hb:=incomingBudget i
 have hd:=sourceMass i
 omega

private theorem m_lt_b (h:Fin 13):m h<13:=by
 have hx: m h+K h=13 := (sourceDims h).2.2
 have hy:=positiveK h
 omega

private theorem slotCe (g:Fin 13): T g+ell g=62:=by
 have h:=(receiverGate g).2.1
 unfold ell
 omega

private theorem spec_away_ord (g i:Fin 13) (hi:i∈sp g) :
 ∀h∈ordinary g,h≠g ∧ h≠i:=by
 intro h hh
 have ho:=ordinary_away g ⟨h,hh⟩
 refine ⟨ho.1,?_⟩
 intro he
 exact ho.2.2 (by simpa [he] using hi)

private theorem localFill_special (g i:Fin 13) (hi:i∈sp g):
 ∃Y:Fin 122→Fin 13→ℂ,∃Z:Fin 122→Fin 62→ℂ,
   Function.Surjective (receiverBlock2039 (incIdeal plan Y Z) (incIdealTag plan) g).mulVec:=by
 classical
 rcases receiverGate g with ⟨_,_,hm,_,hs,hn,_⟩
 have hd:0<d i:=(Finset.mem_filter.mp hi).2.1
 have hg:special i=g:=(Finset.mem_filter.mp hi).2.2
 obtain ⟨hsm,hsd⟩:=specialSums g i hi
 have me:m i≤ell g:=by rwa [hsm] at hm
 obtain ⟨dk,fk,low⟩:=hs i hi
 let p0:Fin (K g):=⟨0,positiveK g⟩
 let M:OrdI g→Nat:=fun h=>m h.val
 let jo:PinnedI g i↪OrdI g:=⟨Subtype.val,Subtype.val_injective⟩
 have needcap:ell g*K g-m i*(d i+1)≤Fintype.card (Σh:OrdI g,Fin (M h)):=by
   change ell g*K g-m i*(d i+1)≤Fintype.card (Σh:OrdI g,Fin (m h.val))
   rw [avail_card]
   rw [Nat.mul_comm (ell g) (K g),Nat.mul_comm (m i) (d i+1)]
   simpa [need,hsm,hsd] using hn
 have free:Fintype.card (PinnedI g i)≤ell g-m i:=by
   simpa only [hsm] using pinned_card g i
 obtain ⟨occ,color,hpin,hcol⟩:=incOrdinarySeatPlan M jo p0
    (fun h=>smallK_all g h.val.val) me dk free needcap
 have pins (h:IncDFull plan i)(ho:h.val∈ordinary g)(p:Fin (K g)):
     color ⟨⟨h.val,ho⟩,Fin.castLEEmb (smallK_all g h.val) p⟩=p:=by
   let u:PinnedI g i:=⟨⟨h.val,ho⟩,h.property⟩
   exact hpin u p
 obtain ⟨Y,eB,hown,hord,hsp,hbox⟩:=
   incMomentLocalY (c:=62) plan i g hg hd p0 rfl
      (sourceDims i).2.1 (sourceDims g).2.2 (sourceMass i) dk fk low
      (fun h=>m_lt_b h.val) (fun h=>smallK_all g h.val) (moment_partition i)
      (ordinary g) (spec_away_ord g i hi) color pins
 let ord:IncOrdCell (ell g) (K g) (m i) (d i)↪Fin 122 :=
   occ.trans (incSubsetMarks plan (ordinary g))
 have ordRead (x:IncOrdCell (ell g) (K g) (m i) (d i))(j:Fin (K g)):
     Y (ord x) (eB j)=if x.val.2=j then 1 else 0:=by
   change Y (incPoint plan (occ x).1.val (occ x).2) (eB j)=_
   rw [hord (occ x) j,hcol x]
 obtain ⟨Z,hZ⟩:=incReceiver_from_marks (c:=62) plan Y g eB p0 rfl
   (slotCe g) me (fixedMarks g) (incOwnerMarks plan i) ord
   (special_fixed_apart g i hi)
   (fun x h=>ordinary_fixed_apart g (occ x) h)
   (fun x h=>ordinary_special_apart g i hi (occ x) h)
   hown (fixedMarks_provenance g) ordRead hsp hbox
 exact ⟨Y,Z,hZ⟩

private theorem localFill_plain (g:Fin 13) (hnone:sp g=∅):
 ∃Y:Fin 122→Fin 13→ℂ,∃Z:Fin 122→Fin 62→ℂ,
   Function.Surjective (receiverBlock2039 (incIdeal plan Y Z) (incIdealTag plan) g).mulVec:=by
 classical
 have hsm:specialM g=0:=by simp [specialM,hnone]
 have hsd:d0 g=0:=by simp [d0,hnone]
 rcases receiverGate g with ⟨_,_,_,_,_,hn,_⟩
 let p0:Fin (K g):=⟨0,positiveK g⟩
 let M:OrdI g→Nat:=fun h=>m h.val
 let jo:Empty↪OrdI g:=⟨Empty.elim,by intro x;cases x⟩
 have needcap:ell g*K g-0*(0+1)≤Fintype.card (Σh:OrdI g,Fin (M h)):=by
   change ell g*K g-0*(0+1)≤Fintype.card (Σh:OrdI g,Fin (m h.val))
   rw [avail_card]
   rw [Nat.mul_comm (ell g) (K g)]
   simpa [need,hsm,hsd] using hn
 obtain ⟨occ,color,_,hcol⟩:=incOrdinarySeatPlan (m:=0) (d:=0) M jo p0
    (fun h=>Empty.elim h) (Nat.zero_le _) (positiveK g)
    (by simp) needcap
 obtain ⟨Y,eB,hown,hord⟩:=incPlainLocalY plan g p0 (sourceDims g).2.2
    (ordinary g) (fun h hh=>(ordinary_away g ⟨h,hh⟩).1) color
 let ord:IncOrdCell (ell g) (K g) 0 0↪Fin 122:=
    occ.trans (incSubsetMarks plan (ordinary g))
 let sp0:Fin 0↪Fin 122:=⟨Fin.elim0,by intro x;exact Fin.elim0 x⟩
 have ordRead (x:IncOrdCell (ell g) (K g) 0 0)(j:Fin (K g)):
     Y (ord x) (eB j)=if x.val.2=j then 1 else 0:=by
   change Y (incPoint plan (occ x).1.val (occ x).2) (eB j)=_
   rw [hord (occ x) j,hcol x]
 obtain ⟨Z,hZ⟩:=incReceiver_from_marks (m:=0) (d:=0) (c:=62) plan Y g eB p0 rfl
    (slotCe g) (Nat.zero_le _) (fixedMarks g) sp0 ord
    (fun j=>Fin.elim0 j)
    (fun x h=>ordinary_fixed_apart g (occ x) h)
    (fun _ j=>Fin.elim0 j)
    hown (fixedMarks_provenance g) ordRead
    (fun j=>Fin.elim0 j) (fun _ j=>Fin.elim0 j)
 exact ⟨Y,Z,hZ⟩

theorem localFill : ∀g:Fin 13,∃Y:Fin 122→Fin 13→ℂ,∃Z:Fin 122→Fin 62→ℂ,
 Function.Surjective (receiverBlock2039 (incIdeal plan Y Z) (incIdealTag plan) g).mulVec := by
 intro g
 by_cases hn:sp g=∅
 · exact localFill_plain g hn
 · obtain ⟨i,hi⟩:=Finset.nonempty_iff_ne_empty.mpr hn
   exact localFill_special g i hi

theorem grid_r122 : GridSpan 13 13 62 122 :=
 grid_of_incidence_local plan detWitness localFill

#print axioms localFill_special
#print axioms localFill_plain
#print axioms localFill
#print axioms grid_r122
end
end RectangularH3.FA2039S.R122Incidence2039
