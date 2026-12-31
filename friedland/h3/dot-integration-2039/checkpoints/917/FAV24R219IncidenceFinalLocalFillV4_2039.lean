import FAV24IncidenceFixedMarksV6ExactTypeV2_2039
import FAV24IncidenceMomentLocalYV4_2039
import FAV24IncidenceReceiverFromMarksV3_2039
import FAV24R219DetWitnessV3_2039
import FAV24IncidencePolyConstructV2_2039
open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S.R219Incidence2039
noncomputable section
set_option maxHeartbeats 1500000

-- Small literal owner arithmetic, no rank or matrix decide.
private theorem sourceMass : ∀i:Fin 13,f i+d i+1=m i := by decide +kernel
private theorem specialSums : ∀g i:Fin 13,i∈sp g→specialM g=m i ∧ d0 g=d i := by decide +kernel

private theorem moment_partition (i:Fin 13) :
 Fintype.card (Σh:IncDFull plan i,Fin (22-plan.M h.val-1))=plan.f i:=by
 classical
 change Fintype.card (Σg:{g:Fin 13//g∈full i},Fin (22-m g.val-1))=f i
 rw [Fintype.card_sigma]
 simp only [Fintype.card_fin]
 change (∑g:(full i), (K g.val-1))=f i
 rw [Finset.sum_coe_sort (full i) (fun g:Fin 13=>K g-1)]
 have hb:=incomingBudget i
 have hd:=sourceMass i
 omega

private theorem m_lt_b (h:Fin 13):m h<22:=by
 have hx: m h+K h=22 := (sourceDims h).2.2
 have hy:=positiveK h
 omega

private theorem slotCe (g:Fin 13): T g+ell g=107:=by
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
 ∃Y:Fin 219→Fin 22→ℂ,∃Z:Fin 219→Fin 107→ℂ,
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
   incMomentLocalY (c:=107) plan i g hg hd p0 rfl
      (sourceDims i).2.1 (sourceDims g).2.2 (sourceMass i) dk fk low
      (fun h=>m_lt_b h.val) (fun h=>smallK_all g h.val) (moment_partition i)
      (ordinary g) (spec_away_ord g i hi) color pins
 let ord:IncOrdCell (ell g) (K g) (m i) (d i)↪Fin 219 :=
   occ.trans (incSubsetMarks plan (ordinary g))
 have ordRead (x:IncOrdCell (ell g) (K g) (m i) (d i))(j:Fin (K g)):
     Y (ord x) (eB j)=if x.val.2=j then 1 else 0:=by
   change Y (incPoint plan (occ x).1.val (occ x).2) (eB j)=_
   rw [hord (occ x) j,hcol x]
 obtain ⟨Z,hZ⟩:=incReceiver_from_marks (c:=107) plan Y g eB p0 rfl
   (slotCe g) me (fixedMarks g) (incOwnerMarks plan i) ord
   (special_fixed_apart g i hi)
   (fun x h=>ordinary_fixed_apart g (occ x) h)
   (fun x h=>ordinary_special_apart g i hi (occ x) h)
   hown (fixedMarks_provenance g) ordRead hsp hbox
 exact ⟨Y,Z,hZ⟩

private theorem localFill_plain (g:Fin 13) (hnone:sp g=∅):
 ∃Y:Fin 219→Fin 22→ℂ,∃Z:Fin 219→Fin 107→ℂ,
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
 let ord:IncOrdCell (ell g) (K g) 0 0↪Fin 219:=
    occ.trans (incSubsetMarks plan (ordinary g))
 let sp0:Fin 0↪Fin 219:=⟨Fin.elim0,by intro x;exact Fin.elim0 x⟩
 have ordRead (x:IncOrdCell (ell g) (K g) 0 0)(j:Fin (K g)):
     Y (ord x) (eB j)=if x.val.2=j then 1 else 0:=by
   change Y (incPoint plan (occ x).1.val (occ x).2) (eB j)=_
   rw [hord (occ x) j,hcol x]
 obtain ⟨Z,hZ⟩:=incReceiver_from_marks (m:=0) (d:=0) (c:=107) plan Y g eB p0 rfl
    (slotCe g) (Nat.zero_le _) (fixedMarks g) sp0 ord
    (fun j=>Fin.elim0 j)
    (fun x h=>ordinary_fixed_apart g (occ x) h)
    (fun _ j=>Fin.elim0 j)
    hown (fixedMarks_provenance g) ordRead
    (fun j=>Fin.elim0 j) (fun _ j=>Fin.elim0 j)
 exact ⟨Y,Z,hZ⟩

theorem localFill : ∀g:Fin 13,∃Y:Fin 219→Fin 22→ℂ,∃Z:Fin 219→Fin 107→ℂ,
 Function.Surjective (receiverBlock2039 (incIdeal plan Y Z) (incIdealTag plan) g).mulVec := by
 intro g
 by_cases hn:sp g=∅
 · exact localFill_plain g hn
 · obtain ⟨i,hi⟩:=Finset.nonempty_iff_ne_empty.mpr hn
   exact localFill_special g i hi

theorem grid_r219 : GridSpan 13 22 107 219 :=
 grid_of_incidence_local plan detWitness localFill

#print axioms localFill_special
#print axioms localFill_plain
#print axioms localFill
#print axioms grid_r219
end
end RectangularH3.FA2039S.R219Incidence2039
