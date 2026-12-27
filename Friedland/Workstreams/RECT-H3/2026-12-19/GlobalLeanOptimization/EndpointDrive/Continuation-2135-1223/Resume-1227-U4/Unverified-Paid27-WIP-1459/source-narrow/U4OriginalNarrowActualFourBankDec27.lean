import U4OriginalNarrowSameFrameDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil RectangularH3.Packet
namespace RectangularH3.V24Central.Frame738
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
noncomputable section
variable {a b c : ℕ}

theorem mass_boundN (ha : 25≤a) (wide : 3*a≤b ∧ 120≤b ∧ b<16*a ∧ (4*a+2≤b ∨ L a b+6≤c) ∧ (220≤b ∨ c≤L a b+13)) (lo : L a b+5≤c) (cap : c≤L a b+27)
    (i : Fin a) : mass a b c i≤b := by
  obtain ⟨_,_,v,pts,_,_⟩:=physicalConstantsN ha wide lo cap
  have hi : mass a b c i ≤ expected a b c/a + 1 := (pts i).2.2.2
  change 2*(expected a b c/a)-b<14 at v
  omega

theorem depth_lowerN (F : Frame738 a b c) (ha : 25≤a) (wide : 3*a≤b ∧ 120≤b ∧ b<16*a ∧ (4*a+2≤b ∨ L a b+6≤c) ∧ (220≤b ∨ c≤L a b+13))
    (lo : L a b+5≤c) (cap : c≤L a b+27) (g : Fin a) : a≤depth a b c g := by
  rw [F.depth_eq]
  exact ((physicalConstantsN ha wide lo cap).2.2.2.2.2 g g).2.1.1

theorem protected_fitN (F : Frame738 a b c) (ha : 25≤a) (wide : 3*a≤b ∧ 120≤b ∧ b<16*a ∧ (4*a+2≤b ∨ L a b+6≤c) ∧ (220≤b ∨ c≤L a b+13))
    (lo : L a b+5≤c) (cap : c≤L a b+27) (g : Fin a) : protectedCount a b c g≤c := by
  have h:=F.depth_lowerN ha wide lo cap g
  unfold depth at h
  omega

theorem fitsN (F : Frame738 a b c) (ha : 25≤a) (wide : 3*a≤b ∧ 120≤b ∧ b<16*a ∧ (4*a+2≤b ∨ L a b+6≤c) ∧ (220≤b ∨ c≤L a b+13))
    (lo : L a b+5≤c) (cap : c≤L a b+27) (g : Fin a) (t : Fin (F.batches g)) :
    F.len g t ≤depth a b c g ∧ ∀ j, F.arms g t j≤15 := by
  obtain ⟨_,_,_,_,bound⟩:=allPacketsN ha wide lo cap
  have h:=usedMarks (part (F.reserveGrp g t)) (F.idx g t).1
  refine ⟨h.2.1.trans ?_,fun j=>(h.2.2 j).trans (Nat.le_of_lt_succ (F.price _).2)⟩
  rw [F.depth_eq]
  exact bound _ g

theorem budgetN (F : Frame738 a b c) (ha : 25≤a) (wide : 3*a≤b ∧ 120≤b ∧ b<16*a ∧ (4*a+2≤b ∨ L a b+6≤c) ∧ (220≤b ∨ c≤L a b+13))
    (lo : L a b+5≤c) (cap : c≤L a b+27) (g : Fin a) :
    Fintype.card (F.Outside g)≤height a b c g*depth a b c g ∧
    Fintype.card (F.Reserved g)+F.orders g+(depth a b c g-1)*15≤
      height a b c g*depth a b c g := by
  obtain ⟨_,_,_,pts,_,data⟩:=physicalConstantsN ha wide lo cap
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
  change _ ∧ (a≤ell ∧ ell≤a+30) ∧ cells≤height a b c g*ell ∧
    4*(m+1)+15*(a+30)+excess a b c g≤cells at h
  unfold ell cells at h
  exact ⟨h.2.2.1,by omega⟩

theorem filler_countN (F : Frame738 a b c) (ha : 25≤a) (wide : 3*a≤b ∧ 120≤b ∧ b<16*a ∧ (4*a+2≤b ∨ L a b+6≤c) ∧ (220≤b ∨ c≤L a b+13))
    (lo : L a b+5≤c) (cap : c≤L a b+27) (g : Fin a) (sl : F.SeatMap g)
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
  have := (F.budgetN ha wide lo cap g).1
  have := F.exactPayment g
  omega

theorem physicalZN (F : Frame738 a b c) (ha : 25≤a) (wide : 3*a≤b ∧ 120≤b ∧ b<16*a ∧ (4*a+2≤b ∨ L a b+6≤c) ∧ (220≤b ∨ c≤L a b+13))
    (lo : L a b+5≤c) (cap : c≤L a b+27) (g : Fin a) : F.PhysicalZ g := by
  let k:=height a b c g
  let e:=depth a b c g
  let pos : F.SeatMap g := fun i=>Fin.castLEEmb (F.fitsN ha wide lo cap g i).1
  let w:=fun i=>packetMarkWeight1225 (pos i) (F.arms g i)
  have mass:=original_reserved_packet_total_counts_real_marks_and_transfer_arms1225 (F.len g) pos (F.arms g)
  have weight (i : Fin (F.batches g)) (u : Fin e) : w i u≤16 :=
    original_reserved_packet_weight_bound_from_its_own_arms1225 (pos i) (F.arms g i)
      (fun j=>by have := (F.fitsN ha wide lo cap g i).2 j;omega) u
  have cost : (∑ i,∑ j,w i j)+(e-1)*15≤k*e := by
    unfold w
    rw [mass]
    exact (F.budgetN ha wide lo cap g).2
  have plan:=original_packet_placement_pays_every_row735 w (d:=15)
    (fun i u v=>by have := weight i u;omega) cost
  obtain ⟨Z0,Q,_,_,split,keep⟩:=
    original_receiver_third_quotient_survives_all_outside_placements1225
      (F.fixedMarks g) (F.protected_fitN ha wide lo cap g) 0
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

theorem lower_massN (ha : 25≤a) (wide : 3*a≤b ∧ 120≤b ∧ b<16*a ∧ (4*a+2≤b ∨ L a b+6≤c) ∧ (220≤b ∨ c≤L a b+13)) (lo : L a b+5≤c) (cap : c≤L a b+27)
    (g i : Fin a) : height a b c g≤mass a b c i := by
  obtain ⟨_,v,_,pts,_,_⟩:=physicalConstantsN ha wide lo cap
  have hi : expected a b c/a ≤ mass a b c i := (pts i).2.2.1
  have hg : expected a b c/a ≤ mass a b c g := (pts g).2.2.1
  change 1≤2*(expected a b c/a)-b at v
  unfold height
  omega

theorem mass_heightN (ha : 25≤a) (wide : 3*a≤b ∧ 120≤b ∧ b<16*a ∧ (4*a+2≤b ∨ L a b+6≤c) ∧ (220≤b ∨ c≤L a b+13)) (lo : L a b+5≤c) (cap : c≤L a b+27)
    (i : Fin a) : height a b c (nxt i)+Order a b c i=mass a b c i := by
  have h:=mass_boundN ha wide lo cap (nxt i)
  have k:=lower_massN ha wide lo cap (nxt i) i
  unfold height at k ⊢
  change _ + (mass a b c i+mass a b c (nxt i)-b)=_
  omega

theorem occupiedN (F : Frame738 a b c) (ha : 25≤a) (wide : 3*a≤b ∧ 120≤b ∧ b<16*a ∧ (4*a+2≤b ∨ L a b+6≤c) ∧ (220≤b ∨ c≤L a b+13))
    (lo : L a b+5≤c) (cap : c≤L a b+27) (g : Fin a)
    (t : Fin (F.batches g)) (x : Fin (F.len g t)) (i : Fin a) (eq : i=F.jOwner g t) :
    ∃ ev : Eval a b c i (1+F.arms g t x),
      F.Genuine g i _ ev ∧
      F.ownerMark i (actualEvaluationAnchor1225 ev)=(F.pin g ⟨t,x⟩).1 ∧
      ∀ y∈actualPhysicalSupportOfPacketEval1225 ev,
        ∃ v:Fin (F.len g t), (F.pin g ⟨t,v⟩).1=F.ownerMark i y := by
  subst i
  obtain ⟨ev,ok,anc,supp⟩:=F.actualPiece g (F.jOwner g t) (mass_heightN ha wide lo cap _)
    (F.reserveGrp g t).2 (part (F.reserveGrp g t)) rfl (F.idx g t).1
    (donor_returns g _).symm (F.column g t) (F.column_reads g t) x
  refine ⟨ev,ok,(congrArg _ anc).trans (F.column_mark g t x),?_⟩
  intro y hy
  obtain ⟨v,rfl⟩:=supp hy
  exact ⟨v,(F.column_mark g t v).symm⟩

theorem reserve_descriptorN (F : Frame738 a b c) (ha : 25≤a) (wide : 3*a≤b ∧ 120≤b ∧ b<16*a ∧ (4*a+2≤b ∨ L a b+6≤c) ∧ (220≤b ∨ c≤L a b+13))
    (lo : L a b+5≤c) (cap : c≤L a b+27) (g : Fin a)
    (t : Fin (F.batches g)) (x : Fin (F.len g t)) (i p : Fin a)
    (eq : i=F.jOwner g t) (ep : nxt i=p) :
    ∃ ev : ActualPacketEval1225 (mass a b c i) (height a b c p) (1+F.arms g t x),
      F.describes g i p _ ev ∧
      F.ownerMark i (actualEvaluationAnchor1225 ev)=(F.pin g ⟨t,x⟩).1 ∧
      ∀ y∈actualPhysicalSupportOfPacketEval1225 ev,
        ∃ v:Fin (F.len g t), (F.pin g ⟨t,v⟩).1=F.ownerMark i y := by
  subst p
  obtain ⟨ev,ok,anchor,supp⟩:=F.occupiedN ha wide lo cap g t x i eq
  exact ⟨ev,fun B h=>⟨i,_,ev,B,ok,h,rfl⟩,anchor,supp⟩

theorem bankN (F : Frame738 a b c) (ha : 25≤a) (wide : 3*a≤b ∧ 120≤b ∧ b<16*a ∧ (4*a+2≤b ∨ L a b+6≤c) ∧ (220≤b ∨ c≤L a b+13))
    (lo : L a b+5≤c) (cap : c≤L a b+27) (g : Fin a) : F.Bank g := by
  let _ : NeZero a:=⟨by omega⟩
  have ha' : 2≤a := by omega
  let M:=mass a b c
  let m:=fun j=>M (rev g j)
  let k:=fun j=>height a b c (prev g j)
  have succ (j) : nxt (rev g j)=prev g j :=
    (original_reverse_owner_order_has_its_actual_successor1225 g).2 j
  obtain ⟨Q,sl,room,fill,Z,_,split,hp,hf⟩:=F.physicalZN ha wide lo cap g
  let f:=fun s=>height a b c g-F.load g sl s
  have coord:=all_unchosen_original_filler_coordinates_come_from_the_actual_reverse_mark_chart1225
    ha' (mass a b c) F.roster g (F.pair_ne g) (R:=F.Reserved g) (S:=Fin (depth a b c g))
  rw [F.pair_roster g] at coord
  obtain ⟨lab,raw,row,ident,read,same,_⟩:=coord (F.pin g) f fill
  have tags (t : Fin (F.batches g)) : ∃ j:Fin (a-2), rev g j=F.jOwner g t := by
    obtain ⟨left,right⟩:=F.donor_out g (F.idx g t).1
    exact (original_strict_donor_slots_cover_exactly_the_unfixed_owners1225
      ha' g _ left right).exists
  choose j0 tags using tags
  choose ev auth anchor supp using fun t x=>
    F.reserve_descriptorN ha wide lo cap g t x _ _ (tags t) (succ (j0 t))
  let allowed:Set (TrueSourceLabel1225 m k) :=
    {z | F.describes g (rev g z.1) (prev g z.1) z.2.1 z.2.2}
  let pins := (F.pin g).trans (Function.Embedding.subtype _)
  have anc (i x) : lab ⟨j0 i,actualEvaluationAnchor1225 (ev i x)⟩=pins ⟨i,x⟩ :=
    (ident _).trans (anchor i x)
  have sup (i x y) (hy : y∈actualPhysicalSupportOfPacketEval1225 (ev i x)) :
      ∃ v:Fin (F.len g i), pins ⟨i,v⟩=lab ⟨j0 i,y⟩ := by
    obtain ⟨v,hv⟩:=supp i x y hy
    exact ⟨v,hv.trans (ident ⟨j0 i,y⟩).symm⟩
  have free (u t) : Matrix.vecMul (Z (raw u t).val) Q=
      (1:Matrix (Fin (depth a b c g)) (Fin (depth a b c g)) ℂ) u := by
    rw [read u t]
    exact hf ⟨u,t⟩
  obtain ⟨I,fin,D,desc,rest⟩:=
    original_placed_F121_receiver_has_an_authentic_polynomial_for_every_named_recipe1225
      ha' g M F.roster.toEmbedding Z (mass_boundN ha wide lo cap)
      (lower_massN ha wide lo cap g) (F.fixedMarks g) Q split
      lab (fun j x=>ident ⟨j,x⟩) (F.len g) sl (F.arms g) j0 ev pins anc sup room raw row
      same (fun i t=>hp ⟨i,t⟩) free allowed auth (fun j x=>F.describes_extra g _ _ (succ j) x)
  refine ⟨I,fin,D,?_,rest⟩
  intro z
  obtain ⟨j,n,e,B,ok,hB,hR⟩:=desc z
  rw [hR]
  exact ok B hB

#print axioms bankN
end
end RectangularH3.V24Central.Frame738
