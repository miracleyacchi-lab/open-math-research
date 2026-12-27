import U5V24AuthenticAbbreviationAttributesFor562OriginalValuesDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil RectangularH3.Packet
namespace RectangularH3.V24Central.Frame738
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
noncomputable section
variable {a b c : ℕ}

theorem mass_boundLow28 (covered : lowScope28 a b c)
    (i : Fin a) : mass a b c i≤b := by
  obtain ⟨_,_,v,_,pts,_⟩:=lowFacts28 covered
  exact (pts i).2.2.2.trans v

theorem depth_lowerLow28 (F : Frame738 a b c) (covered : lowScope28 a b c) (g : Fin a) : 1≤depth a b c g := by
  rw [F.depth_eq]
  exact le_trans (Nat.le_add_left _ _) ((lowFacts28 covered).2.2.2.2.2.2.2 g g).1

theorem protected_fitLow28 (F : Frame738 a b c) (covered : lowScope28 a b c) (g : Fin a) : protectedCount a b c g≤c := by
  have h:=F.depth_lowerLow28 covered g
  unfold depth at h
  omega

theorem fitsLow28 (F : Frame738 a b c) (covered : lowScope28 a b c) (g : Fin a) (t : Fin (F.batches g)) :
    F.len g t ≤depth a b c g ∧ ∀ j, F.arms g t j≤cap28 a b c := by
  obtain ⟨_,_,_,_,bound⟩:=allPacketsLow28 covered
  have h:=usedMarks (part (F.reserveGrp g t)) (F.idx g t).1
  refine ⟨h.2.1.trans ?_,fun j=>(h.2.2 j).trans (((lowFacts28 covered).2.2.2.2.1 _).2.1)⟩
  rw [F.depth_eq]
  exact bound _ g

theorem budgetLow28 (F : Frame738 a b c) (covered : lowScope28 a b c) (g : Fin a) :
    Fintype.card (F.Outside g)≤height a b c g*depth a b c g ∧
    Fintype.card (F.Reserved g)+F.orders g+(depth a b c g-1)*cap28 a b c≤
      height a b c g*depth a b c g := by
  obtain ⟨_,_,_,_,pts,_,_,data⟩:=lowFacts28 covered
  let m:=expected a b c/a
  have bound : Fintype.card (F.Reserved g)≤4*(m+1) := by
    rw [F.reserve_count]
    calc
      _ ≤ ∑ _ : Fin 4, (m+1) := Finset.sum_le_sum fun j _=>(pts (donor g j)).2.2.2
      _ = _ := by simp
  rw [F.exactPayment,F.depth_eq,F.outer_count]
  have h:=data g g
  let ell:=c-b-Order a b c (prior g)
  let cells:=expected a b c-b-Order a b c (prior g)
  change _ ∧ cells≤height a b c g*ell ∧
    4*(m+1)+(ell-1)*cap28 a b c+excess a b c g≤cells at h
  unfold ell cells at h
  exact ⟨h.2.1,by omega⟩

theorem filler_countLow28 (F : Frame738 a b c) (covered : lowScope28 a b c) (g : Fin a) (sl : F.SeatMap g)
    (room : ∀ s,F.load g sl s≤height a b c g) :
    Fintype.card (F.Free g)=Fintype.card (F.Fillers g sl)+excess a b c g := by
  have count : (∑ s,F.load g sl s)=Fintype.card (F.Reserved g)+F.orders g := by
    let pi : Fin (F.batches g)→Equiv.Perm (Fin (depth a b c g)) := fun _=>Equiv.refl _
    calc
      _ = ∑ s,∑ i, packetMarkWeight1225 (sl i) (F.arms g i) s := by
        exact Finset.sum_congr rfl fun s _=>
          (original_inverse_packet_slots_really_count_those_marks_only1225
            (F.len g) sl (F.arms g) pi s).1.symm
      _ = _ := by
        rw [Finset.sum_comm]
        exact original_reserved_packet_total_counts_real_marks_and_transfer_arms1225
          (F.len g) sl (F.arms g)
  have fill : Fintype.card (F.Fillers g sl)+(∑ s,F.load g sl s)=
      height a b c g*depth a b c g := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin,←Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun s _=>Nat.sub_add_cancel (room s))]
    simp [Nat.mul_comm]
  rw [Fintype.card_subtype_compl (fun z=>z∈Set.range (F.pin g)),Fintype.card_range]
  have := (F.budgetLow28 covered g).1
  have := F.exactPayment g
  omega

theorem physicalZLow28 (F : Frame738 a b c) (covered : lowScope28 a b c) (g : Fin a) : F.PhysicalZ g := by
  let k:=height a b c g
  let e:=depth a b c g
  let pos : F.SeatMap g := fun i=>Fin.castLEEmb (F.fitsLow28 covered g i).1
  let w:=fun i=>packetMarkWeight1225 (pos i) (F.arms g i)
  have mass:=original_reserved_packet_total_counts_real_marks_and_transfer_arms1225 (F.len g) pos (F.arms g)
  have weight (i : Fin (F.batches g)) (u : Fin e) : w i u≤cap28 a b c+1 :=
    original_reserved_packet_weight_bound_from_its_own_arms1225 (pos i) (F.arms g i)
      (fun j=>by have := (F.fitsLow28 covered g i).2 j;omega) u
  have cost : (∑ i,∑ j,w i j)+(e-1)*cap28 a b c≤k*e := by
    unfold w
    rw [mass]
    exact (F.budgetLow28 covered g).2
  have plan:=original_packet_placement_pays_every_row735 w (d:=cap28 a b c)
    (fun i u v=>by have := weight i u;omega) cost
  obtain ⟨Z0,Q,_,_,split,keep⟩:=
    original_receiver_third_quotient_survives_all_outside_placements1225
      (F.fixedMarks g) (F.protected_fitLow28 covered g) 0
  let outside : F.Outside g ↪ Fin (expected a b c):=Function.Embedding.subtype _
  obtain ⟨pi,room,fill,Z,hp,hf,hk⟩:=
    physical_receiver_from_same_permutation_and_original_split1225 (F.pin g) outside
      (fun j=>j.1) (fun j=>pos j.1 j.2) w mass plan (F.payments g).2.2 Q split.lifted Z0
  let sl : F.SeatMap g := fun i=>(pos i).trans (pi i).symm.toEmbedding
  have eq : (fun s=>∑ i,w i (pi i s))=F.load g sl := by
    funext s
    exact (original_inverse_packet_slots_really_count_those_marks_only1225
      (F.len g) pos (F.arms g) pi s).1
  have fixed := keep Z (fun j=>hk (F.fixedMarks g j)
    (fun u h=>(F.pin g u).2 ⟨finSumFinEquiv.symm j,h.symm⟩)
    (fun u h=>(fill u).1.2 ⟨finSumFinEquiv.symm j,h.symm⟩))
  let extra (v:Fin e→ℕ) : Prop :=
    (∀ s,v s≤k) ∧
    ∃ f:((s:Fin e) × Fin (k-v s)) ↪ F.Free g,
      ∀ j,Matrix.vecMul (Z (f j).1.1) Q=(1:Matrix (Fin e) (Fin e) ℂ) j.1
  have h : extra (fun s=>∑ i,w i (pi i s)):=⟨room,fill,hf⟩
  rw [eq] at h
  obtain ⟨hroom,fil,hfil⟩:=h
  exact ⟨Q,sl,hroom,fil,Z,fixed.1,fixed.2,hp,hfil⟩

theorem lower_massLow28 (covered : lowScope28 a b c)
    (g i : Fin a) : height a b c g≤mass a b c i := by
  obtain ⟨_,v,_,_,pts,_⟩:=lowFacts28 covered
  have hi : expected a b c/a ≤ mass a b c i := (pts i).2.2.1
  have hg : expected a b c/a ≤ mass a b c g := (pts g).2.2.1
  change 1≤2*(expected a b c/a)-b at v
  unfold height
  omega

theorem mass_heightLow28 (covered : lowScope28 a b c)
    (i : Fin a) : height a b c (nxt i)+Order a b c i=mass a b c i := by
  have h:=mass_boundLow28 covered (nxt i)
  have k:=lower_massLow28 covered (nxt i) i
  unfold height at k ⊢
  change _ + (mass a b c i+mass a b c (nxt i)-b)=_
  omega

#print axioms budgetLow28
#print axioms filler_countLow28
end
end RectangularH3.V24Central.Frame738
